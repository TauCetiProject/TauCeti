/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuasiUnipotentPoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Naturality
import TauCeti.Algebra.Bialgebra.Rat
import TauCeti.Algebra.Module.NatInt

/-!
# The monodromy operator of a quasi-unipotent point

Let `H` be a commutative Hopf algebra over `R`, the coordinate ring of an affine group `G`, which is
also a `ℚ`-algebra, and let `g` be a point of `G` with values in `R`. If `g ^ m` is locally
unipotent for some `m ≠ 0`, the *monodromy operator* of `g` is the tangent vector

```text
N = m⁻¹ • log (g ^ m)
```

at the identity. It does not depend on `m`. The point `g * exp (-N)` has finite order and commutes
with `exp N`. So a quasi-unipotent point is the product of a point of finite order and the
exponential of a tangent vector fixed by it, and this decomposition is unique.

The construction uses neither a faithful representation nor a Jordan decomposition, and it works
over nonreduced base rings. It is the analogue for affine groups of `Units.monodromy` and
`Units.finOrderPart`. If `g` is not quasi-unipotent, then `N = 0` by definition.

## Main declarations

* `TauCeti.HopfAlgebra.monodromy`: the monodromy operator.
* `TauCeti.HopfAlgebra.monodromy_eq_inverse_smul_logPoint_pow`: independence of the exponent.
* `TauCeti.HopfAlgebra.finOrderPart`: the part of finite order.
* `TauCeti.HopfAlgebra.isOfFinOrder_finOrderPart`: it has finite order for a quasi-unipotent point.
* `TauCeti.HopfAlgebra.monodromy_mul_toConv_expPoint` and
  `TauCeti.HopfAlgebra.finOrderPart_mul_toConv_expPoint`: the decomposition is unique.
* `TauCeti.HopfAlgebra.monodromy_toConv_expPoint` and
  `TauCeti.HopfAlgebra.finOrderPart_toConv_expPoint`: the parts of `exp d` are `d` and `1`.
* `TauCeti.HopfAlgebra.derivationComp_monodromy` and
  `TauCeti.HopfAlgebra.mapDomain_finOrderPart`: both parts are natural in the group.
* `TauCeti.HopfAlgebra.monodromy_conj` and `TauCeti.HopfAlgebra.finOrderPart_conj`: both parts are
  equivariant for conjugation.
* `TauCeti.HopfAlgebra.monodromy_pointsBaseChange` and
  `TauCeti.HopfAlgebra.finOrderPart_pointsBaseChange`: both parts commute with base change.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in
  *Modular functions of one variable II*, Lecture Notes in Math. 349 (1973), §8.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.2.4 and Proposition VIII.2.5.
-/

public section

open TensorProduct WithConv TauCeti.Bialgebra

namespace TauCeti.HopfAlgebra

variable {R H K : Type*} [CommRing R] [CommRing H] [CommRing K] [_root_.HopfAlgebra R H]
  [_root_.HopfAlgebra R K] [Algebra ℚ H]

section Monodromy

variable {g : WithConv (H →ₐ[R] R)}

/-- The logarithm of one locally unipotent power determines the logarithms of all others. -/
private theorem nsmul_inverse_smul_logPoint_pow {k m : ℕ} (hm : m ≠ 0)
    (hk : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom (g ^ k)).toLinearMap - 1) ^ n) x = 0)
    (h : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom (g ^ m)).toLinearMap - 1) ^ n) x = 0) :
    k • Ring.inverse (m : R) • logPoint (g ^ m) h = logPoint (g ^ k) hk := by
  have e : (g ^ m) ^ k = (g ^ k) ^ m := pow_right_comm g m k
  have h₁ := logPoint_pow _ h k (exists_pow_rightTranslationAlgHom_pow_sub_one_apply_eq_zero h k)
  have h₂ := logPoint_pow _ hk m (exists_pow_rightTranslationAlgHom_pow_sub_one_apply_eq_zero hk m)
  simp only [e] at h₁
  rw [smul_comm, ← h₁, h₂]
  exact Ring.inverse_natCast_smul_nsmul (Bialgebra.isUnit_natCast_of_ne_zero R H hm) _

open Classical in
/-- **The monodromy operator of a quasi-unipotent point** `g` of an affine group: the tangent vector
`m⁻¹ • log (g ^ m)` for an exponent `m ≠ 0` such that `g ^ m` is locally unipotent. It is zero if
`g` is not quasi-unipotent. -/
noncomputable def monodromy (g : WithConv (H →ₐ[R] R)) : Derivation R H (CounitAlgebra R H R) :=
  if h : IsQuasiUnipotentPoint g then
    Ring.inverse ((isQuasiUnipotentPoint_iff.mp h).choose : R) •
      logPoint _ (isQuasiUnipotentPoint_iff.mp h).choose_spec.2
  else 0

/-- The monodromy operator of a point that is not quasi-unipotent is zero by definition. -/
@[simp]
theorem monodromy_of_not_isQuasiUnipotentPoint (hg : ¬ IsQuasiUnipotentPoint g) :
    monodromy g = 0 := by
  rw [monodromy, dite_eq_right hg]

/-- **The monodromy operator does not depend on the exponent.** -/
theorem monodromy_eq_inverse_smul_logPoint_pow {m : ℕ} (hm : m ≠ 0)
    (h : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom (g ^ m)).toLinearMap - 1) ^ n) x = 0) :
    monodromy g = Ring.inverse (m : R) • logPoint (g ^ m) h := by
  have hg : IsQuasiUnipotentPoint g := isQuasiUnipotentPoint_iff.mpr ⟨m, hm, h⟩
  have hk := (isQuasiUnipotentPoint_iff.mp hg).choose_spec
  rw [monodromy, dite_eq_left hg, ← nsmul_inverse_smul_logPoint_pow hm hk.2 h]
  exact Ring.inverse_natCast_smul_nsmul (Bialgebra.isUnit_natCast_of_ne_zero R H hk.1) _

/-- If `g ^ m` is locally unipotent, then `m` times the monodromy operator is its logarithm. -/
theorem nsmul_monodromy {m : ℕ}
    (h : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom (g ^ m)).toLinearMap - 1) ^ n) x = 0) :
    m • monodromy g = logPoint (g ^ m) h := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [zero_smul, pow_zero, logPoint_one]
  · rw [monodromy_eq_inverse_smul_logPoint_pow hm h, nsmul_inverse_smul_logPoint_pow hm h h]

/-- The monodromy operator of a locally unipotent point is its logarithm. -/
theorem monodromy_eq_logPoint
    (h : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0) :
    monodromy g = logPoint g h := by
  have h₁ : ∀ x : H, ∃ n : ℕ,
      (((rightTranslationAlgHom (g ^ (1 : ℕ))).toLinearMap - 1) ^ n) x = 0 := by
    rwa [pow_one]
  rw [← one_smul ℕ (monodromy g), nsmul_monodromy h₁]
  simp only [pow_one]

/-- The monodromy operator of a point of finite order is zero. -/
theorem monodromy_eq_zero_of_isOfFinOrder (hg : IsOfFinOrder g) : monodromy g = 0 := by
  have h : ∀ x : H, ∃ n : ℕ,
      (((rightTranslationAlgHom (g ^ orderOf g)).toLinearMap - 1) ^ n) x = 0 :=
    fun _ ↦ ⟨1, by simp [pow_orderOf_eq_one]⟩
  rw [monodromy_eq_inverse_smul_logPoint_pow hg.orderOf_pos.ne' h]
  simp only [pow_orderOf_eq_one, logPoint_one, smul_zero]

/-- The monodromy operator of the identity point is zero. -/
@[simp]
theorem monodromy_one : monodromy (1 : WithConv (H →ₐ[R] R)) = 0 :=
  monodromy_eq_zero_of_isOfFinOrder IsOfFinOrder.one

variable (g) in
/-- **The invariant vector field of the monodromy operator is locally nilpotent.** -/
theorem exists_iterate_leftInvariantDerivation_monodromy_eq_zero (x : H) :
    ∃ n, (leftInvariantDerivation (monodromy g))^[n] x = 0 := by
  by_cases hg : IsQuasiUnipotentPoint g
  · obtain ⟨m, hm, h⟩ := isQuasiUnipotentPoint_iff.mp hg
    rw [monodromy_eq_inverse_smul_logPoint_pow hm h]
    exact exists_iterate_leftInvariantDerivation_smul_eq_zero
      (exists_iterate_leftInvariantDerivation_logPoint_eq_zero _ h) _ x
  · exact ⟨1, by simp [monodromy_of_not_isQuasiUnipotentPoint hg]⟩

variable (g) in
/-- The monodromy operator of a power. -/
@[simp]
theorem monodromy_pow (q : ℕ) : monodromy (g ^ q) = q • monodromy g := by
  by_cases hg : IsQuasiUnipotentPoint g
  · obtain ⟨m, hm, h⟩ := isQuasiUnipotentPoint_iff.mp hg
    have e : (g ^ m) ^ q = (g ^ q) ^ m := pow_right_comm g m q
    have hq := exists_pow_rightTranslationAlgHom_pow_sub_one_apply_eq_zero h q
    have hlog := logPoint_pow _ h q hq
    simp only [e] at hq hlog
    rw [monodromy_eq_inverse_smul_logPoint_pow hm hq, monodromy_eq_inverse_smul_logPoint_pow hm h,
      hlog, smul_comm]
  rcases eq_or_ne q 0 with rfl | hq
  · rw [pow_zero, monodromy_one, zero_smul]
  · rw [monodromy_of_not_isQuasiUnipotentPoint hg,
      monodromy_of_not_isQuasiUnipotentPoint (mt (isQuasiUnipotentPoint_pow_iff hq).mp hg),
      smul_zero]

variable (g) in
/-- The monodromy operator of the inverse of a point. -/
@[simp]
theorem monodromy_inv : monodromy g⁻¹ = -monodromy g := by
  by_cases hg : IsQuasiUnipotentPoint g
  · obtain ⟨m, hm, h⟩ := isQuasiUnipotentPoint_iff.mp hg
    have hi := exists_pow_rightTranslationAlgHom_inv_sub_one_apply_eq_zero h
    have hlog := logPoint_inv _ h hi
    simp only [← inv_pow] at hi hlog
    rw [monodromy_eq_inverse_smul_logPoint_pow hm hi, monodromy_eq_inverse_smul_logPoint_pow hm h,
      hlog, smul_neg]
  · rw [monodromy_of_not_isQuasiUnipotentPoint hg,
      monodromy_of_not_isQuasiUnipotentPoint (mt isQuasiUnipotentPoint_inv_iff.mp hg), neg_zero]

variable (g) in
/-- The monodromy operator of an integer power. -/
@[simp]
theorem monodromy_zpow (n : ℤ) : monodromy (g ^ n) = n • monodromy g := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

end Monodromy

section Naturality

variable [Algebra ℚ K] {g : WithConv (K →ₐ[R] R)}

/-- **Naturality of the monodromy operator**: the differential of a homomorphism of affine groups
sends the monodromy operator of a quasi-unipotent point to that of its image. -/
theorem derivationComp_monodromy (hg : IsQuasiUnipotentPoint g) (f : H →ₐc[R] K) :
    derivationComp f (monodromy g) = monodromy (BialgHom.mapDomain f g) := by
  obtain ⟨m, hm, h⟩ := isQuasiUnipotentPoint_iff.mp hg
  have hf := f.exists_pow_rightTranslationAlgHom_mapDomain_sub_one_apply_eq_zero _ h
  have hlog := f.derivationComp_logPoint _ h hf
  have e : BialgHom.mapDomain f (g ^ m) = BialgHom.mapDomain f g ^ m := map_pow _ g m
  simp only [e] at hf hlog
  rw [monodromy_eq_inverse_smul_logPoint_pow hm h, monodromy_eq_inverse_smul_logPoint_pow hm hf,
    ← hlog]
  exact map_smul (derivationComp f) _ _

/-- For a closed subgroup, the monodromy operator is computed in the ambient group, also for a point
that is not quasi-unipotent. -/
theorem derivationComp_monodromy_of_surjective {f : H →ₐc[R] K} (hf : Function.Surjective f)
    (g : WithConv (K →ₐ[R] R)) :
    derivationComp f (monodromy g) = monodromy (BialgHom.mapDomain f g) := by
  by_cases hg : IsQuasiUnipotentPoint g
  · exact derivationComp_monodromy hg f
  · rw [monodromy_of_not_isQuasiUnipotentPoint hg, monodromy_of_not_isQuasiUnipotentPoint
      (mt (isQuasiUnipotentPoint_mapDomain_iff hf).mp hg), map_zero]

end Naturality

section FinOrderPart

variable (g h : WithConv (H →ₐ[R] R))

/-- **The monodromy operator is equivariant for conjugation**: the monodromy operator of
`h * g * h⁻¹` is `Ad(h) N`, for `N` the monodromy operator of `g`. -/
@[simp]
theorem monodromy_conj :
    monodromy (h * g * h⁻¹) =
      derivationComp (pointConjugationBialgEquiv h).toBialgHom (monodromy g) := by
  rw [derivationComp_monodromy_of_surjective (pointConjugationBialgEquiv_surjective h),
    mapDomain_pointConjugationBialgEquiv_self]

/-- A point fixes its monodromy operator under the adjoint action. -/
@[simp]
theorem derivationComp_pointConjugationBialgEquiv_monodromy :
    derivationComp (pointConjugationBialgEquiv g).toBialgHom (monodromy g) = monodromy g := by
  rw [← monodromy_conj, mul_inv_cancel_right]

/-- A point commutes with the exponential of its monodromy operator. -/
theorem commute_toConv_expPoint_monodromy :
    Commute g (toConv (expPoint (monodromy g)
      (exists_iterate_leftInvariantDerivation_monodromy_eq_zero g))) :=
  (WithConv.commute_toConv_expPoint_iff _).mpr
    (derivationComp_pointConjugationBialgEquiv_monodromy g)

/-- **The part of finite order of a quasi-unipotent point** `g`: the product of `g` and the inverse
of the exponential of its monodromy operator. If `g` is not quasi-unipotent, this is `g`. -/
noncomputable def finOrderPart : WithConv (H →ₐ[R] R) :=
  g * (toConv (expPoint (monodromy g)
    (exists_iterate_leftInvariantDerivation_monodromy_eq_zero g)))⁻¹

/-- The defining formula of the part of finite order. -/
theorem finOrderPart_def :
    finOrderPart g = g * (toConv (expPoint (monodromy g)
      (exists_iterate_leftInvariantDerivation_monodromy_eq_zero g)))⁻¹ := by
  rw [finOrderPart]

/-- **The decomposition of a point** into its part of finite order and the exponential of its
monodromy operator. -/
@[simp]
theorem finOrderPart_mul_toConv_expPoint_monodromy
    (hN : ∀ x, ∃ n, (leftInvariantDerivation (monodromy g))^[n] x = 0) :
    finOrderPart g * toConv (expPoint (monodromy g) hN) = g := by
  rw [finOrderPart, inv_mul_cancel_right]

/-- The part of finite order commutes with the exponential of the monodromy operator. -/
theorem commute_finOrderPart_toConv_expPoint_monodromy :
    Commute (finOrderPart g) (toConv (expPoint (monodromy g)
      (exists_iterate_leftInvariantDerivation_monodromy_eq_zero g))) :=
  (commute_toConv_expPoint_monodromy g).mul_left (Commute.refl _).inv_left

/-- **The part of finite order fixes the monodromy operator** under the adjoint action. -/
@[simp]
theorem derivationComp_pointConjugationBialgEquiv_finOrderPart_monodromy :
    derivationComp (pointConjugationBialgEquiv (finOrderPart g)).toBialgHom (monodromy g) =
      monodromy g :=
  (WithConv.commute_toConv_expPoint_iff _).mp (commute_finOrderPart_toConv_expPoint_monodromy g)

variable {g}

/-- A point with zero monodromy operator is its own part of finite order. -/
theorem finOrderPart_eq_self_of_monodromy_eq_zero (hg : monodromy g = 0) : finOrderPart g = g := by
  simp only [finOrderPart, hg, expPoint_zero, toConv_counitAlgHom, inv_one, mul_one]

/-- A point of finite order is its own part of finite order. -/
theorem finOrderPart_eq_self_of_isOfFinOrder (hg : IsOfFinOrder g) : finOrderPart g = g :=
  finOrderPart_eq_self_of_monodromy_eq_zero (monodromy_eq_zero_of_isOfFinOrder hg)

/-- The part of finite order of a point that is not quasi-unipotent is the point. -/
@[simp]
theorem finOrderPart_of_not_isQuasiUnipotentPoint (hg : ¬ IsQuasiUnipotentPoint g) :
    finOrderPart g = g :=
  finOrderPart_eq_self_of_monodromy_eq_zero (monodromy_of_not_isQuasiUnipotentPoint hg)

/-- The part of finite order of the identity point is the identity. -/
@[simp]
theorem finOrderPart_one : finOrderPart (1 : WithConv (H →ₐ[R] R)) = 1 :=
  finOrderPart_eq_self_of_isOfFinOrder IsOfFinOrder.one

/-- The part of finite order of a locally unipotent point is the identity. -/
theorem finOrderPart_eq_one
    (hg : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom g).toLinearMap - 1) ^ n) x = 0) :
    finOrderPart g = 1 := by
  simp only [finOrderPart, monodromy_eq_logPoint hg, expPoint_logPoint, toConv_ofConv,
    mul_inv_cancel]

variable (g) in
/-- The part of finite order of a power. -/
@[simp]
theorem finOrderPart_pow (q : ℕ) : finOrderPart (g ^ q) = finOrderPart g ^ q := by
  have hN := exists_iterate_leftInvariantDerivation_monodromy_eq_zero g
  rw [finOrderPart, finOrderPart, (commute_toConv_expPoint_monodromy g).inv_right.mul_pow, inv_pow]
  simp only [monodromy_pow, toConv_expPoint_nsmul _ hN]

variable (g) in
/-- The part of finite order of the inverse of a point. -/
@[simp]
theorem finOrderPart_inv : finOrderPart g⁻¹ = (finOrderPart g)⁻¹ := by
  have hN := exists_iterate_leftInvariantDerivation_monodromy_eq_zero g
  rw [finOrderPart, finOrderPart, (commute_toConv_expPoint_monodromy g).inv_right.mul_inv]
  simp only [monodromy_inv, toConv_expPoint_neg _ hN]

variable (g) in
/-- The part of finite order of an integer power. -/
@[simp]
theorem finOrderPart_zpow (n : ℤ) : finOrderPart (g ^ n) = finOrderPart g ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

/-- **The part of finite order of a quasi-unipotent point has finite order.** -/
theorem isOfFinOrder_finOrderPart (hg : IsQuasiUnipotentPoint g) :
    IsOfFinOrder (finOrderPart g) := by
  obtain ⟨m, hm, h⟩ := isQuasiUnipotentPoint_iff.mp hg
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, Nat.pos_of_ne_zero hm, ?_⟩
  rw [← finOrderPart_pow, finOrderPart_eq_one h]

variable (g) in
/-- The part of finite order is quasi-unipotent if and only if the point is. -/
@[simp]
theorem isQuasiUnipotentPoint_finOrderPart_iff :
    IsQuasiUnipotentPoint (finOrderPart g) ↔ IsQuasiUnipotentPoint g := by
  by_cases hg : IsQuasiUnipotentPoint g
  · simp only [hg, (isOfFinOrder_finOrderPart hg).isQuasiUnipotentPoint]
  · rw [finOrderPart_of_not_isQuasiUnipotentPoint hg]

variable (g) in
/-- The monodromy operator of the part of finite order is zero. -/
@[simp]
theorem monodromy_finOrderPart : monodromy (finOrderPart g) = 0 := by
  by_cases hg : IsQuasiUnipotentPoint g
  · exact monodromy_eq_zero_of_isOfFinOrder (isOfFinOrder_finOrderPart hg)
  · rw [finOrderPart_of_not_isQuasiUnipotentPoint hg, monodromy_of_not_isQuasiUnipotentPoint hg]

variable (g) in
/-- The part of finite order is its own part of finite order. -/
@[simp]
theorem finOrderPart_finOrderPart : finOrderPart (finOrderPart g) = finOrderPart g :=
  finOrderPart_eq_self_of_monodromy_eq_zero (monodromy_finOrderPart g)

end FinOrderPart

section ExpPoint

variable {d : Derivation R H (CounitAlgebra R H R)}
  (hd : ∀ x, ∃ n, (leftInvariantDerivation d)^[n] x = 0)

/-- The exponential of a tangent vector is quasi-unipotent. -/
@[simp]
theorem isQuasiUnipotentPoint_toConv_expPoint : IsQuasiUnipotentPoint (toConv (expPoint d hd)) :=
  isQuasiUnipotentPoint_of_exists_pow_sub_one_apply_eq_zero
    (exists_pow_rightTranslationAlgHom_expPoint_sub_one_apply_eq_zero d hd)

/-- The monodromy operator of the exponential of a tangent vector is the tangent vector. -/
@[simp]
theorem monodromy_toConv_expPoint : monodromy (toConv (expPoint d hd)) = d := by
  rw [monodromy_eq_logPoint
    (exists_pow_rightTranslationAlgHom_expPoint_sub_one_apply_eq_zero d hd), logPoint_expPoint]

/-- The part of finite order of the exponential of a tangent vector is the identity. -/
@[simp]
theorem finOrderPart_toConv_expPoint : finOrderPart (toConv (expPoint d hd)) = 1 :=
  finOrderPart_eq_one (exists_pow_rightTranslationAlgHom_expPoint_sub_one_apply_eq_zero d hd)

end ExpPoint

section Unique

variable {v : WithConv (H →ₐ[R] R)} {d : Derivation R H (CounitAlgebra R H R)}
  (hv : IsOfFinOrder v) (hd : ∀ x, ∃ n, (leftInvariantDerivation d)^[n] x = 0)
  (hc : Commute v (toConv (expPoint d hd)))

include hv hc

/-- The product of a point of finite order and the exponential of a tangent vector that commute is
quasi-unipotent, with monodromy operator the tangent vector. -/
private theorem isQuasiUnipotentPoint_and_monodromy_mul_toConv_expPoint :
    IsQuasiUnipotentPoint (v * toConv (expPoint d hd)) ∧
      monodromy (v * toConv (expPoint d hd)) = d := by
  have hm := hv.orderOf_pos.ne'
  have hn := exists_iterate_leftInvariantDerivation_nsmul_eq_zero hd (orderOf v)
  have e : toConv (expPoint (orderOf v • d) hn) = (v * toConv (expPoint d hd)) ^ orderOf v := by
    rw [hc.mul_pow, pow_orderOf_eq_one, one_mul, toConv_expPoint_nsmul d hd]
  have h := exists_pow_rightTranslationAlgHom_expPoint_sub_one_apply_eq_zero _ hn
  rw [e] at h
  refine ⟨isQuasiUnipotentPoint_iff.mpr ⟨_, hm, h⟩, ?_⟩
  rw [monodromy_eq_inverse_smul_logPoint_pow hm h, logPoint_eq_of_toConv_expPoint_eq _ hn h e]
  exact Ring.inverse_natCast_smul_nsmul (Bialgebra.isUnit_natCast_of_ne_zero R H hm) _

/-- The product of a point of finite order and the exponential of a tangent vector that commute is
quasi-unipotent. -/
@[simp]
theorem isQuasiUnipotentPoint_mul_toConv_expPoint :
    IsQuasiUnipotentPoint (v * toConv (expPoint d hd)) :=
  (isQuasiUnipotentPoint_and_monodromy_mul_toConv_expPoint hv hd hc).1

/-- **Uniqueness of the monodromy operator**: if a point `v` of finite order commutes with `exp d`,
then `d` is the monodromy operator of `v * exp d`. -/
@[simp]
theorem monodromy_mul_toConv_expPoint : monodromy (v * toConv (expPoint d hd)) = d :=
  (isQuasiUnipotentPoint_and_monodromy_mul_toConv_expPoint hv hd hc).2

/-- **Uniqueness of the part of finite order**: if a point `v` of finite order commutes with
`exp d`, then `v` is the part of finite order of `v * exp d`. -/
@[simp]
theorem finOrderPart_mul_toConv_expPoint : finOrderPart (v * toConv (expPoint d hd)) = v := by
  rw [finOrderPart]
  simp only [monodromy_mul_toConv_expPoint hv hd hc, mul_inv_cancel_right]

end Unique

section Map

variable [Algebra ℚ K]

/-- **Naturality of the part of finite order** under homomorphisms of affine groups. -/
theorem mapDomain_finOrderPart {g : WithConv (K →ₐ[R] R)} (hg : IsQuasiUnipotentPoint g)
    (f : H →ₐc[R] K) :
    BialgHom.mapDomain f (finOrderPart g) = finOrderPart (BialgHom.mapDomain f g) := by
  rw [finOrderPart, finOrderPart, map_mul, map_inv, f.mapDomain_toConv_expPoint _ _
    (f.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero _
      (exists_iterate_leftInvariantDerivation_monodromy_eq_zero g))]
  simp only [derivationComp_monodromy hg f]

/-- For a closed subgroup, the part of finite order is computed in the ambient group, also for a
point that is not quasi-unipotent. -/
theorem mapDomain_finOrderPart_of_surjective {f : H →ₐc[R] K} (hf : Function.Surjective f)
    (g : WithConv (K →ₐ[R] R)) :
    BialgHom.mapDomain f (finOrderPart g) = finOrderPart (BialgHom.mapDomain f g) := by
  by_cases hg : IsQuasiUnipotentPoint g
  · exact mapDomain_finOrderPart hg f
  · rw [finOrderPart_of_not_isQuasiUnipotentPoint hg, finOrderPart_of_not_isQuasiUnipotentPoint
      (mt (isQuasiUnipotentPoint_mapDomain_iff hf).mp hg)]

omit [Algebra ℚ K] in
/-- The part of finite order of a conjugate. -/
@[simp]
theorem finOrderPart_conj (g h : WithConv (H →ₐ[R] R)) :
    finOrderPart (h * g * h⁻¹) = h * finOrderPart g * h⁻¹ := by
  simp only [← mapDomain_pointConjugationBialgEquiv_self,
    mapDomain_finOrderPart_of_surjective (pointConjugationBialgEquiv_surjective h)]

end Map

section BaseChange

variable (S : Type*) [CommRing S] [Algebra R S] [Algebra ℚ (S ⊗[R] H)]
  {g : WithConv (H →ₐ[R] R)}

/-- The base change of a quasi-unipotent point, decomposed along the base changes of its parts. -/
private theorem pointsBaseChange_decomposition (hg : IsQuasiUnipotentPoint g) :
    monodromy (AlgHom.pointsBaseChange S g) =
        tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) (monodromy g)) ∧
      finOrderPart (AlgHom.pointsBaseChange S g) =
        AlgHom.pointsBaseChange S (finOrderPart g) := by
  have hN := exists_iterate_leftInvariantDerivation_monodromy_eq_zero g
  have hNS : ∀ z : S ⊗[R] H, ∃ n, (leftInvariantDerivation (tangentBaseChangeLieEquiv
      (Derivation.mapValue (Algebra.ofId R S) (monodromy g))))^[n] z = 0 := by
    rw [leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue]
    exact Derivation.exists_iterate_baseChange_eq_zero hN
  have hexp := toConv_expPoint_tangentBaseChangeLieEquiv_mapValue _ hN hNS
  have hv := (AlgHom.pointsBaseChange S).isOfFinOrder (isOfFinOrder_finOrderPart hg)
  have hc := (commute_finOrderPart_toConv_expPoint_monodromy g).map (AlgHom.pointsBaseChange S)
  rw [← hexp] at hc
  have hg' : AlgHom.pointsBaseChange S (finOrderPart g) * toConv (expPoint _ hNS) =
      AlgHom.pointsBaseChange S g := by
    rw [hexp, ← map_mul, finOrderPart_mul_toConv_expPoint_monodromy]
  rw [← hg']
  exact ⟨monodromy_mul_toConv_expPoint hv hNS hc, finOrderPart_mul_toConv_expPoint hv hNS hc⟩

/-- **The monodromy operator commutes with base change.** -/
theorem monodromy_pointsBaseChange (hg : IsQuasiUnipotentPoint g) :
    monodromy (AlgHom.pointsBaseChange S g) =
      tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId R S) (monodromy g)) :=
  (pointsBaseChange_decomposition S hg).1

/-- **The part of finite order commutes with base change.** -/
theorem finOrderPart_pointsBaseChange (hg : IsQuasiUnipotentPoint g) :
    finOrderPart (AlgHom.pointsBaseChange S g) = AlgHom.pointsBaseChange S (finOrderPart g) :=
  (pointsBaseChange_decomposition S hg).2

end BaseChange

end TauCeti.HopfAlgebra
