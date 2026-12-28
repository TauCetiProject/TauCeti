/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Polynomial
public import TauCeti.RingTheory.Etale.FrobeniusLift.Linearization

import Mathlib.Algebra.Divisibility.Prod
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.RingTheory.DeltaRing.Completion
import TauCeti.RingTheory.Etale.Idempotent
import TauCeti.RingTheory.Ideal.Maps

/-!
# Checks for the completed étale Frobenius

These checks compute `TauCeti.DeltaRing.IsFrobeniusLift.completedEtaleFrobenius` in examples, and
show that neither étaleness nor the completion can be dropped.

* The `p`-adic completion of a formally étale `ℤ`-algebra `R` has exactly one Frobenius lift. For
  `R = ℤ × ℤ` it is the identity. If `i ∈ R` is a square root of `-1`, as in `R = ℤ[i, 1 / 2]`, then
  it sends `i` to `-i` at the prime `3`, which is inert in `ℤ[i]`, and fixes `i` at the prime `5`,
  which splits. If `p` is invertible in `R`, the completion is zero.
* The ring `ℤ[i]` is ramified at `2`, and its `2`-adic completion has no Frobenius lift.
* The smooth `ℤ`-algebra `ℤ[t]` is not étale, and its `p`-adic completion has two different
  Frobenius lifts, extending `t ↦ t ^ p` and `t ↦ t ^ p + p`.
* The Frobenius lift `t ↦ t ^ p` of `ℤ[t]` does not extend to the étale `ℤ[t]`-algebra
  `ℤ[t, 1 / (1 - t)]`. It extends to its completion, where `1 / (1 - t)` goes to
  `1 / (1 - t ^ p)`.
* The linearization of the completed étale Frobenius of `ℤ[t]` over itself is an isomorphism which
  sends `1 ⊗ t` to `t ^ p`. The Frobenius lift `t ↦ t ^ p` itself is not surjective on the
  completion of `ℤ[t]`, so it does not linearize to an isomorphism over `ℤ`, over which `ℤ[t]` is
  not étale.
* The map `ℤ[t] → ℤ` with `t ↦ 0` is not flat, and it intertwines `t ↦ t ^ p` with the identity. At
  `p = 2` both paths around the naturality square send `t + 2` to `2`. This is not the square of the
  image of `t + 2`, which is `4`.
-/

public section

namespace TauCeti.Examples.EtaleFrobeniusLift

open Function Ideal Polynomial DeltaRing

variable (p : ℕ) [hp : Fact p.Prime]

section Int

variable {R : Type*} [CommRing R] [Algebra.FormallyEtale ℤ R] {i : R}

/-- The `p`-adic completion of a formally étale `ℤ`-algebra has exactly one Frobenius lift. -/
example : ∃! φ : AdicCompletion (span {(p : R)}) R →+* AdicCompletion (span {(p : R)}) R,
    IsFrobeniusLift p φ :=
  ⟨isFrobeniusLift_id_int.completedEtaleFrobenius R,
    isFrobeniusLift_id_int.isFrobeniusLift_completedEtaleFrobenius R,
    fun _ ↦ isFrobeniusLift_id_int.eq_completedEtaleFrobenius (Subsingleton.elim _ _)⟩

/-- The completed étale Frobenius of `ℤ × ℤ` is the identity. -/
example : isFrobeniusLift_id_int.completedEtaleFrobenius (p := p) (ℤ × ℤ) = RingHom.id _ := by
  refine (isFrobeniusLift_id_int.eq_completedEtaleFrobenius (Subsingleton.elim _ _) <|
    isFrobeniusLift_adicCompletion_iff.mpr fun x ↦ ?_).symm
  have h : (p : ℤ × ℤ) ∣ x - x ^ p := prod_dvd_iff.mpr
    ⟨isFrobeniusLift_id_int.dvd_sub_pow x.1, isFrobeniusLift_id_int.dvd_sub_pow x.2⟩
  simpa using map_dvd (algebraMap (ℤ × ℤ) (AdicCompletion (span {(p : ℤ × ℤ)}) (ℤ × ℤ))) h

/-- At the inert prime `3`, the completed étale Frobenius sends a square root `i` of `-1` to
`-i`. -/
example (hi : i ^ 2 = -1) :
    isFrobeniusLift_id_int.completedEtaleFrobenius (p := 3) R (algebraMap R _ i) =
      algebraMap R _ (-i) := by
  rw [isFrobeniusLift_id_int.completedEtaleFrobenius_algebraMap_of_pow_eq_one (n := 4) (by decide)
    (by rw [pow_mul i 2 2, hi, neg_one_sq]), pow_succ, hi, neg_one_mul]

/-- At the split prime `5`, it fixes `i`. -/
example [Fact (Nat.Prime 5)] (hi : i ^ 2 = -1) :
    isFrobeniusLift_id_int.completedEtaleFrobenius (p := 5) R (algebraMap R _ i) =
      algebraMap R _ i := by
  have h4 : i ^ 4 = 1 := by rw [pow_mul i 2 2, hi, neg_one_sq]
  rw [isFrobeniusLift_id_int.completedEtaleFrobenius_algebraMap_of_pow_eq_one (by decide) h4,
    pow_succ, h4, one_mul]

omit [Algebra.FormallyEtale ℤ R] hp in
/-- At a prime `p` which is invertible in `R`, the `p`-adic completion is the zero ring, so its
Frobenius is its only endomorphism. -/
example (h : IsUnit (p : R)) : Subsingleton (AdicCompletion (span {(p : R)}) R) := by
  rw [span_singleton_eq_top.mpr h]
  exact IsHausdorff.subsingleton (R := R) inferInstance

/-- The `2`-adic completion of `ℤ[i]` has no Frobenius lift. -/
example (φ : AdicCompletion (span {((2 : ℕ) : GaussianInt)}) GaussianInt →+*
    AdicCompletion (span {((2 : ℕ) : GaussianInt)}) GaussianInt) : ¬ IsFrobeniusLift 2 φ := by
  intro hφ
  have hi : algebraMap GaussianInt (AdicCompletion (span {((2 : ℕ) : GaussianInt)}) GaussianInt)
      ⟨0, 1⟩ ^ 2 = -1 := by
    rw [← map_pow, show (⟨0, 1⟩ : GaussianInt) ^ 2 = -1 by decide, map_neg, map_one]
  -- The image of `i` is `2 y - 1` for some `y`, and it squares to `-1`, so `2 = 4 (y - y ^ 2)`.
  obtain ⟨y, hy⟩ := hφ.dvd_sub_pow (algebraMap GaussianInt _ ⟨0, 1⟩)
  have hy' : φ (algebraMap GaussianInt _ ⟨0, 1⟩) = 2 * y - 1 := by linear_combination hy + hi
  have hsq : (2 * y - 1) ^ 2 = -1 := by rw [← hy', ← map_pow, hi, map_neg, map_one]
  -- Hence `4` divides `2` in `ℤ[i]`, which is impossible as `16` does not divide the norm `4`.
  have h2 : ((2 : ℕ) : GaussianInt) ^ 2 ∣ 2 :=
    AdicCompletion.natCast_pow_dvd_algebraMap_iff.mp
      ⟨y - y ^ 2, by rw [map_ofNat]; linear_combination hsq⟩
  have h := map_dvd (Zsqrtd.normMonoidHom (d := -1)) h2
  revert h
  decide

end Int

/-- For `R = ℤ` the twist is trivial and the linearization is the identity. -/
example (x : AdicCompletion (span {(p : ℤ)}) ℤ) :
    isFrobeniusLift_id_int.completedEtaleFrobeniusLinearization ℤ 1 (pow_one _).symm
      (AlgebraTwist.completionMk _ (RingHom.id ℤ) p x) = x := by simp

section Polynomial

/-- The map `t ↦ t ^ p` is a Frobenius lift of `ℤ[t]`. -/
theorem isFrobeniusLift_expand : IsFrobeniusLift p (expand ℤ p : ℤ[X] →+* ℤ[X]) := by
  have h : eval₂RingHom (C.comp (RingHom.id ℤ)) (X ^ p) = (expand ℤ p : ℤ[X] →+* ℤ[X]) :=
    ringHom_ext (by simp) (by simp)
  exact h ▸ isFrobeniusLift_id_int.polynomial (by simp)

/-- The `p`-adic completion of `ℤ[t]` has two different Frobenius lifts. -/
example : ∃ φ φ' : AdicCompletion (span {(p : ℤ[X])}) ℤ[X] →+*
      AdicCompletion (span {(p : ℤ[X])}) ℤ[X],
    IsFrobeniusLift p φ ∧ IsFrobeniusLift p φ' ∧ φ ≠ φ' := by
  -- They extend `t ↦ t ^ p` and `t ↦ t ^ p + p`.
  have hψ : IsFrobeniusLift p (eval₂RingHom (C.comp (RingHom.id ℤ)) (X ^ p + (p : ℤ[X]))) :=
    isFrobeniusLift_id_int.polynomial (by simp)
  refine ⟨(isFrobeniusLift_expand p).completedEtaleFrobenius ℤ[X],
    hψ.completedEtaleFrobenius ℤ[X],
    (isFrobeniusLift_expand p).isFrobeniusLift_completedEtaleFrobenius ℤ[X],
    hψ.isFrobeniusLift_completedEtaleFrobenius ℤ[X], fun h ↦ ?_⟩
  -- If they were equal, then `p` would be zero in the completion, so `p ^ 2` would divide `p`.
  have hp0 : (p : AdicCompletion (span {(p : ℤ[X])}) ℤ[X]) = 0 := by
    simpa using congr($h (algebraMap ℤ[X] _ X))
  have hdvd : (p : ℤ[X]) ^ 2 ∣ (p : ℤ[X]) ^ 1 :=
    AdicCompletion.natCast_pow_dvd_algebraMap_iff.mp (by simp [hp0])
  have hprime : Prime (p : ℤ[X]) := by
    simpa using prime_C_iff.mpr (Nat.prime_iff_prime_int.mp hp.out)
  exact absurd ((pow_dvd_pow_iff hprime.ne_zero hprime.not_isUnit).mp hdvd) (by decide)

/-- The second iterate of the completed étale Frobenius sends `t + 2` to `t ^ (p ^ 2) + 2`. -/
example : ((isFrobeniusLift_expand p).completedEtaleFrobenius ℤ[X])^[2]
    (algebraMap ℤ[X] _ (X + 2)) = algebraMap ℤ[X] _ (X ^ p ^ 2 + 2) := by
  rw [IsFrobeniusLift.completedEtaleFrobenius_iterate_algebraMap]
  simp [pow_two, pow_mul, map_ofNat]

/-- The linearization of the completed étale Frobenius of `ℤ[t]` over itself is an isomorphism, by
the general theorem. It sends the scalar `t` to `t` and `1 ⊗ t` to `t ^ p`. -/
example : ∃ L : AlgebraTwist.Completion (AdicCompletion (span {(p : ℤ[X])}) ℤ[X])
      (expand ℤ p : ℤ[X] →+* ℤ[X]) p ≃ₐ[ℤ[X]] AdicCompletion (span {(p : ℤ[X])}) ℤ[X],
    L (algebraMap ℤ[X] _ X) = algebraMap ℤ[X] _ X ∧
      L (AlgebraTwist.completionMk _ _ p (algebraMap ℤ[X] _ X)) = algebraMap ℤ[X] _ (X ^ p) :=
  ⟨(isFrobeniusLift_expand p).completedEtaleFrobeniusLinearization ℤ[X] 1 (pow_one _).symm,
    AlgEquiv.commutes _ _, by simp⟩

/-- The linearization fails to be an isomorphism for smooth algebras. Over `ℤ`, whose Frobenius lift
is the identity, linearizing does not change the Frobenius lift of the completion of `ℤ[t]`, and
`t` is not in its image. -/
example : ¬ Surjective ((isFrobeniusLift_expand p).completedEtaleFrobenius ℤ[X]) := by
  intro h
  obtain ⟨y, hy⟩ := h (algebraMap ℤ[X] _ X)
  -- Modulo `p`, `y` is a polynomial `f`, so `p` divides `t - f(t ^ p)`.
  obtain ⟨f, hf⟩ :=
    AdicCompletion.exists_sub_algebraMap_mem_map_pow (Submodule.fg_span_singleton (p : ℤ[X])) 1 y
  rw [pow_one, map_span_natCast, mem_span_singleton] at hf
  have h₁ := map_dvd ((isFrobeniusLift_expand p).completedEtaleFrobenius ℤ[X]) hf
  rw [map_natCast, map_sub, hy, IsFrobeniusLift.completedEtaleFrobenius_algebraMap, ← map_sub] at h₁
  replace h₁ : (p : ℤ[X]) ^ 1 ∣ X - (expand ℤ p : ℤ[X] →+* ℤ[X]) f :=
    AdicCompletion.natCast_pow_dvd_algebraMap_iff.mp (by rwa [pow_one])
  rw [pow_one, RingHom.coe_coe] at h₁
  -- The coefficient of `t` in `t - f(t ^ p)` is `1`.
  have h₂ : (p : ℤ) ∣ (X - expand ℤ p f : ℤ[X]).coeff 1 := by
    obtain ⟨g, hg⟩ := h₁
    exact ⟨g.coeff 1, by simpa using congr(($hg).coeff 1)⟩
  rw [coeff_sub, coeff_X_one, coeff_expand hp.out.pos,
    ite_eq_right (fun h ↦ hp.out.one_lt.ne' (Nat.dvd_one.mp h)), sub_zero] at h₂
  exact hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h₂)

section Away

variable {R : Type*} [CommRing R] [Algebra ℤ[X] R] [IsLocalization.Away (1 - X : ℤ[X]) R]

/-- The Frobenius lift `t ↦ t ^ p` of `ℤ[t]` does not extend to a ring endomorphism of
`ℤ[t, 1 / (1 - t)]`. -/
example (σ : R →+* R) :
    σ.comp (algebraMap ℤ[X] R) ≠ (algebraMap ℤ[X] R).comp (expand ℤ p : ℤ[X] →+* ℤ[X]) := by
  intro hσ
  -- As `1 - t` is a unit, so is its image `1 - t ^ p`.
  have h₁ : IsUnit (algebraMap ℤ[X] R (1 - X ^ p)) := by
    have h := (IsLocalization.Away.algebraMap_isUnit (S := R) (1 - X : ℤ[X])).map σ
    have hσX : σ (algebraMap ℤ[X] R (1 - X)) = algebraMap ℤ[X] R (1 - X ^ p) := by
      rw [← RingHom.comp_apply, hσ]
      simp
    rwa [hσX] at h
  -- Evaluate at a primitive `p`-th root of unity `ζ`: `1 - ζ` is a unit, but `1 - ζ ^ p = 0`.
  have hζ := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  have h₂ : IsUnit (aeval (R := ℤ) (Complex.exp (2 * Real.pi * Complex.I / p)) (1 - X : ℤ[X])) := by
    simpa [sub_eq_zero] using (hζ.ne_one hp.out.one_lt).symm
  have h₃ := h₁.map (IsLocalization.Away.lift (S := R) (1 - X : ℤ[X])
    (g := (aeval (R := ℤ) (Complex.exp (2 * Real.pi * Complex.I / p))).toRingHom) h₂)
  rw [IsLocalization.Away.lift_eq] at h₃
  simp [hζ.pow_eq_one] at h₃

/-- The Frobenius lift `t ↦ t ^ p` of `ℤ[t]` extends to the `p`-adic completion of
`ℤ[t, 1 / (1 - t)]`, and it sends `1 / (1 - t)` to `1 / (1 - t ^ p)`. -/
example [Algebra.FormallyEtale ℤ[X] R] : (isFrobeniusLift_expand p).completedEtaleFrobenius R
    (algebraMap R _ (IsLocalization.Away.invSelf (1 - X : ℤ[X]))) *
      algebraMap ℤ[X] _ (1 - X ^ p) = 1 := by
  have h := congr((isFrobeniusLift_expand p).completedEtaleFrobenius R
    (algebraMap R _ $(IsLocalization.Away.mul_invSelf (S := R) (1 - X : ℤ[X]))))
  simpa [mul_comm, ← IsScalarTower.algebraMap_apply] using h

end Away

section Naturality

/-- The map of `p`-adic completions induced by the map `ℤ[t] → ℤ` with `t ↦ 0`. -/
noncomputable def completedEvalZero :
    AdicCompletion (span {(p : ℤ[X])}) ℤ[X] →+* AdicCompletion (span {(p : ℤ)}) ℤ :=
  AdicCompletion.liftOfComplete (J := span {(p : AdicCompletion (span {(p : ℤ)}) ℤ)})
    ((algebraMap ℤ _).comp (evalRingHom 0)) (map_span_natCast _ p).le

omit hp in
/-- The induced map sends a polynomial `f` to `f(0)`. -/
@[simp]
theorem completedEvalZero_algebraMap (f : ℤ[X]) :
    completedEvalZero p (algebraMap ℤ[X] _ f) = algebraMap ℤ _ (f.eval 0) := by
  rw [completedEvalZero, AdicCompletion.liftOfComplete_algebraMap, RingHom.comp_apply,
    coe_evalRingHom]

/-- The map induced by `ℤ[t] → ℤ`, `t ↦ 0`, intertwines the completed étale Frobenius maps,
although `ℤ` is not flat over `ℤ[t]`. -/
theorem semiconj_completedEvalZero :
    Semiconj (completedEvalZero p) ((isFrobeniusLift_expand p).completedEtaleFrobenius ℤ[X])
      (isFrobeniusLift_id_int.completedEtaleFrobenius ℤ) :=
  (isFrobeniusLift_expand p).semiconj_completedEtaleFrobenius_of_semiconj isFrobeniusLift_id_int
    (f := evalRingHom 0) (fun f ↦ by simp [expand_eval, hp.out.ne_zero])
    (RingHom.ext (completedEvalZero_algebraMap p))

/-- At `p = 2`, the element `t + 2` goes to `2` along both paths of the naturality square. The
square of its image is `4`, so the completed étale Frobenius is the squaring map only modulo `2`. -/
example :
    completedEvalZero 2
        ((isFrobeniusLift_expand 2).completedEtaleFrobenius ℤ[X] (algebraMap ℤ[X] _ (X + 2))) = 2 ∧
      isFrobeniusLift_id_int.completedEtaleFrobenius ℤ
        (completedEvalZero 2 (algebraMap ℤ[X] _ (X + 2))) = 2 ∧
      completedEvalZero 2 (algebraMap ℤ[X] _ (X + 2)) ^ 2 = 4 := by
  have hX : completedEvalZero 2 (algebraMap ℤ[X] _ (X + 2)) = 2 :=
    (completedEvalZero_algebraMap 2 _).trans (by simp)
  rw [semiconj_completedEvalZero 2, hX, map_ofNat]
  norm_num

/-- At `p = 2`, both paths around the naturality square of the linearizations send
`(t + 3) ⊗ (t + 2)`, with the scalar `t + 3` on the left, to `3 * 2 = 6`. -/
example :
    let L := (isFrobeniusLift_expand 2).completedEtaleFrobeniusLinearization ℤ[X] 1 (pow_one _).symm
    let L' := isFrobeniusLift_id_int.completedEtaleFrobeniusLinearization (p := 2) ℤ 1
      (pow_one _).symm
    let x := algebraMap ℤ[X] _ (X + 3) *
      AlgebraTwist.completionMk _ (expand ℤ 2 : ℤ[X] →+* ℤ[X]) 2 (algebraMap ℤ[X] _ (X + 2))
    completedEvalZero 2 (L x) = 6 ∧
      L' (AlgebraTwist.completionMapRingHom 2 (evalRingHom 0) (fun f ↦ by simp [expand_eval])
        (completedEvalZero 2) (completedEvalZero_algebraMap 2) x) = 6 := by
  intro L L' x
  have h : completedEvalZero 2 (L x) = 6 := by
    have hx : L x = algebraMap ℤ[X] _ ((X + 3) * expand ℤ 2 (X + 2)) := by
      rw [map_mul, L.commutes, IsFrobeniusLift.completedEtaleFrobeniusLinearization_completionMk,
        iterate_one, IsFrobeniusLift.completedEtaleFrobenius_algebraMap, ← map_mul, RingHom.coe_coe]
    rw [hx, completedEvalZero_algebraMap, eval_mul, expand_eval]
    norm_num
  exact ⟨h, (IsFrobeniusLift.map_completedEtaleFrobeniusLinearization _ _
    (fun f ↦ by simp [expand_eval]) (completedEvalZero_algebraMap 2) 1 _ _ x).symm.trans h⟩

end Naturality

end Polynomial

end TauCeti.Examples.EtaleFrobeniusLift
