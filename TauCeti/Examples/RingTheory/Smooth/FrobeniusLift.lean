/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.PadicInt.Basic
public import TauCeti.RingTheory.DeltaRing.PadicInt
public import TauCeti.RingTheory.DeltaRing.Polynomial
public import TauCeti.RingTheory.Smooth.FrobeniusLift
public import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Checks for Frobenius-compatible lifts of residue points

These checks compute `TauCeti.frobeniusCompatibleLift` on the affine line.

* Over `W(k)`, for `k` perfect of characteristic `p`, with the Frobenius lift that applies the
  Witt-vector Frobenius `φ` to the coefficients and sends `X` to `X ^ p`, the compatible lift of
  the residue point `X ↦ [x]` sends `X` to the Teichmüller representative `[x]`, because
  `φ [x] = [x] ^ p`. In particular the residue points `0` and `1` lift to `X ↦ 0` and `X ↦ 1`.
* Over `ℤ_p` with `σ (X) = X ^ p`, the point `X ↦ p` lifts the residue point `0` but does not
  intertwine `σ` with the identity, since `p ^ p ≠ p`. So the compatible lift is not an arbitrary
  lift.
* Over `ℤ_p` with `σ (X) = X ^ p + p`, the compatible lift of the residue point `0` sends `X` to a
  solution of `y = y ^ p + p`, which is congruent to `p` modulo `p ^ 2`, not to `0`.
-/

public section

noncomputable section

namespace TauCeti.Examples.FrobeniusLift

open Polynomial DeltaRing Function

variable (p : ℕ) [hp : Fact p.Prime]

section WittVector

variable (k : Type*) [CommRing k] [CharP k p] [PerfectRing k p]

/-- The Frobenius lift `∑ aₙ Xⁿ ↦ ∑ φ(aₙ) X ^ (p n)` of `W(k)[X]`. -/
abbrev σW : (WittVector p k)[X] →+* (WittVector p k)[X] :=
  eval₂RingHom (C.comp WittVector.frobenius) (X ^ p)

/-- `TauCeti.Examples.FrobeniusLift.σW` is a Frobenius lift. -/
theorem isFrobeniusLift_σW : IsFrobeniusLift p (σW p k) :=
  (WittVector.isFrobeniusLift_frobenius p k).polynomial (by simp)

/-- `TauCeti.Examples.FrobeniusLift.σW` is semilinear over the Witt-vector Frobenius. -/
theorem semiconj_algebraMap_σW :
    Semiconj (algebraMap (WittVector p k) (WittVector p k)[X]) (WittVector.frobeniusEquiv p k)
      (σW p k) :=
  fun r ↦ by simp [algebraMap_eq]

/-- Over `W(k)[X]` with `X ↦ X ^ p`, the compatible lift of the residue point `X ↦ [x]` is
evaluation at the Teichmüller representative `[x]`. -/
theorem frobeniusCompatibleLift_teichmuller (x : k) :
    frobeniusCompatibleLift (F := WittVector.frobeniusEquiv p k) (isFrobeniusLift_σW p k)
        (WittVector.isFrobeniusLift_frobenius p k)
        (semiconj_algebraMap_σW p k)
        ((Ideal.Quotient.mkₐ _ _).comp (aeval (WittVector.teichmuller p x))) =
      aeval (WittVector.teichmuller p x) := by
  refine (eq_frobeniusCompatibleLift _ _ _ _ rfl ?_).symm
  have h : (aeval (WittVector.teichmuller p x) : _ →ₐ[WittVector p k] _).toRingHom.comp (σW p k) =
      (WittVector.frobeniusEquiv p k : WittVector p k →+* WittVector p k).comp
        (aeval (WittVector.teichmuller p x)).toRingHom :=
    ringHom_ext (fun a ↦ by simp) (by simp [WittVector.frobenius_teichmuller])
  exact fun f ↦ by simpa using RingHom.congr_fun h f

example (x : k) :
    frobeniusCompatibleLift (F := WittVector.frobeniusEquiv p k) (isFrobeniusLift_σW p k)
        (WittVector.isFrobeniusLift_frobenius p k)
        (semiconj_algebraMap_σW p k)
        ((Ideal.Quotient.mkₐ _ _).comp (aeval (WittVector.teichmuller p x))) X =
      WittVector.teichmuller p x := by
  rw [frobeniusCompatibleLift_teichmuller, aeval_X]

/-- The residue point `0` of the affine line over `W(k)` lifts to `X ↦ 0`. -/
example :
    frobeniusCompatibleLift (F := WittVector.frobeniusEquiv p k) (isFrobeniusLift_σW p k)
        (WittVector.isFrobeniusLift_frobenius p k)
        (semiconj_algebraMap_σW p k) ((Ideal.Quotient.mkₐ _ _).comp (aeval 0)) X = 0 := by
  simpa using congr($(frobeniusCompatibleLift_teichmuller p k 0) X)

/-- The residue point `1` of the affine line over `W(k)` lifts to `X ↦ 1`. -/
example :
    frobeniusCompatibleLift (F := WittVector.frobeniusEquiv p k) (isFrobeniusLift_σW p k)
        (WittVector.isFrobeniusLift_frobenius p k)
        (semiconj_algebraMap_σW p k) ((Ideal.Quotient.mkₐ _ _).comp (aeval 1)) X = 1 := by
  simpa using congr($(frobeniusCompatibleLift_teichmuller p k 1) X)

end WittVector

section PadicInt

/-- The Frobenius lift `∑ aₙ Xⁿ ↦ ∑ aₙ gⁿ` of `ℤ_p[X]`, for `g ≡ X ^ p` modulo `p`. -/
abbrev σZ (g : ℤ_[p][X]) : ℤ_[p][X] →+* ℤ_[p][X] :=
  eval₂RingHom (C.comp (RingHom.id ℤ_[p])) g

/-- `TauCeti.Examples.FrobeniusLift.σZ` is `ℤ_p`-linear. -/
theorem semiconj_algebraMap_σZ (g : ℤ_[p][X]) :
    Semiconj (algebraMap ℤ_[p] ℤ_[p][X]) (RingEquiv.refl ℤ_[p]) (σZ p g) :=
  fun r ↦ by simp [algebraMap_eq]

/-- With `σ (X) = X ^ p`, the point `X ↦ p`, which lifts the residue point `0`, does not
intertwine `σ` with the identity of `ℤ_p`: `p ^ p ≠ p`. -/
theorem not_semiconj_aeval_p : ¬ Semiconj (aeval (p : ℤ_[p])) (σZ p (X ^ p)) id := by
  intro h
  have hX : (p : ℤ_[p]) ^ p = p := by simpa using h X
  -- `p ^ p = p` would make `p ^ (p - 1)`, hence `p`, a unit of `ℤ_p`.
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have hunit : (p : ℤ_[p]) ^ (p - 1) = 1 := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ_[p]) ≠ 0)
    rw [← pow_succ', hp1, hX, mul_one]
  have hp2 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  exact PadicInt.not_isUnit_iff_dvd.mpr dvd_rfl (IsUnit.of_pow_eq_one hunit hp2)

/-- `TauCeti.Examples.FrobeniusLift.σZ` is a Frobenius lift when `g ≡ X ^ p` modulo `p`. -/
theorem isFrobeniusLift_σZ {g : ℤ_[p][X]} (hg : (p : ℤ_[p][X]) ∣ g - X ^ p) :
    IsFrobeniusLift p (σZ p g) :=
  isFrobeniusLift_id_padicInt.polynomial hg

/-- With `σ (X) = X ^ p + p`, an `ℤ_p`-point lifting the residue point `0` and intertwining `σ`
with the identity of `ℤ_p` sends `X` to an element congruent to `p` modulo `p ^ 2`. -/
theorem sq_dvd_X_sub_p_of_semiconj {P : ℤ_[p][X] →ₐ[ℤ_[p]] ℤ_[p]}
    (hPa : (Ideal.Quotient.mkₐ ℤ_[p] _).comp P =
      (Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {(p : ℤ_[p])})).comp (aeval 0))
    (hP : Semiconj P (σZ p (X ^ p + C (p : ℤ_[p]))) (RingEquiv.refl ℤ_[p])) :
    (p : ℤ_[p]) ^ 2 ∣ P X - p := by
  -- `y = P X` reduces to `0` modulo `p` and satisfies `y = y ^ p + p`.
  have hred : (p : ℤ_[p]) ∣ P X := by
    simpa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] using congr($hPa X)
  have hfix : P (σZ p (X ^ p + C (p : ℤ_[p])) X) = P X := hP X
  simp only [coe_eval₂RingHom, eval₂_X, map_add, map_pow, map_natCast] at hfix
  rw [← hfix, add_sub_cancel_right]
  exact (pow_dvd_pow _ hp.out.two_le).trans (pow_dvd_pow_of_dvd hred p)

/-- With `σ (X) = X ^ p + p`, the compatible lift of the residue point `0` sends `X` to an
element congruent to `p` modulo `p ^ 2`. -/
theorem sq_dvd_frobeniusCompatibleLift_X_sub_p :
    (p : ℤ_[p]) ^ 2 ∣ frobeniusCompatibleLift (F := RingEquiv.refl ℤ_[p])
      (isFrobeniusLift_σZ p (g := X ^ p + C (p : ℤ_[p])) (by simp)) isFrobeniusLift_id_padicInt
      (semiconj_algebraMap_σZ p _)
      ((Ideal.Quotient.mkₐ _ _).comp (aeval 0)) X - p :=
  sq_dvd_X_sub_p_of_semiconj p (mkₐ_comp_frobeniusCompatibleLift _ _ _ _)
    (semiconj_frobeniusCompatibleLift _ _ _ _)

end PadicInt

end TauCeti.Examples.FrobeniusLift
