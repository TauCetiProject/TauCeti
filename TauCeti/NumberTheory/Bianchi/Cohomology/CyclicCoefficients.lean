/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Explicit coefficient checks for an infinite cyclic group and the rational translation group

This file records two explicit checks from the Bianchi modular forms roadmap, §1.6.

For the infinite cyclic group `Γ = ℤ = Multiplicative ℤ` and trivial coefficients `A`,
`H¹(Γ, A)` is the group of homomorphisms `Γ → A`, hence is canonically `A`; in particular
`H¹(ℤ, ℤ) ≅ ℤ` and `H¹(ℤ, ℚ) ≅ ℚ`.

For the non-arithmetic rational translation group `Γ = (ℚ, +)`, there are no nonzero additive
homomorphisms `ℚ → ℤ`, whereas there is a nonzero additive homomorphism `ℚ → ℚ` (the identity).

## Main results

* `TauCeti.Bianchi.cyclicH1TrivialEquiv`: `H¹(Multiplicative ℤ, A) ≃ₗ[k] A` for a trivial
  representation `A`.
* `TauCeti.Bianchi.cyclicH1IntEquiv` and `TauCeti.Bianchi.cyclicH1RatEquiv`: the integral and
  rational forms `H¹(ℤ, ℤ) ≅ ℤ` and `H¹(ℤ, ℚ) ≅ ℚ`.
* `TauCeti.Bianchi.subsingleton_addMonoidHom_rat_int`: every additive homomorphism `ℚ → ℤ`
  vanishes.
* `TauCeti.Bianchi.exists_ne_zero_addMonoidHom_rat_rat`: there is a nonzero additive
  homomorphism `ℚ → ℚ`.
-/

public section

noncomputable section

open groupCohomology

namespace TauCeti.Bianchi

/-- Reinterpret `Additive (Multiplicative ℤ)` as `ℤ`. -/
private def additiveMultiplicativeIntEquiv : Additive (Multiplicative ℤ) ≃+ ℤ where
  toFun x := (Additive.toMul x).toAdd
  invFun n := Additive.ofMul (Multiplicative.ofAdd n)
  map_add' := fun _ _ ↦ rfl
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

/-- Additive homomorphisms from `Additive (Multiplicative ℤ)` to `A` are determined by their
value at the generator and are equivalent to `A`. -/
private def cyclicHomEquiv (k : Type) [CommRing k] (A : Type) [AddCommGroup A] [Module k A] :
    (Additive (Multiplicative ℤ) →+ A) ≃ₗ[k] A where
  toFun f := f (Additive.ofMul (Multiplicative.ofAdd 1))
  invFun a :=
    { toFun := fun x ↦ additiveMultiplicativeIntEquiv x • a
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [map_add, add_zsmul] }
  map_add' f g := by simp
  map_smul' c f := by simp
  left_inv f := by
    apply AddMonoidHom.ext
    intro x
    let g : Additive (Multiplicative ℤ) :=
      Additive.ofMul (Multiplicative.ofAdd 1)
    change additiveMultiplicativeIntEquiv x • f g = f x
    have hx : x = additiveMultiplicativeIntEquiv x •
        g := by
      apply additiveMultiplicativeIntEquiv.injective
      rw [map_zsmul]
      change additiveMultiplicativeIntEquiv x =
        additiveMultiplicativeIntEquiv x * additiveMultiplicativeIntEquiv
          g
      rw [show additiveMultiplicativeIntEquiv g = 1 from rfl]
      simp
    conv_rhs => rw [hx]
    rw [map_zsmul]
  right_inv a := by
    change additiveMultiplicativeIntEquiv
      (Additive.ofMul (Multiplicative.ofAdd 1) : Additive (Multiplicative ℤ)) • a = a
    rw [show additiveMultiplicativeIntEquiv
        (Additive.ofMul (Multiplicative.ofAdd 1) : Additive (Multiplicative ℤ)) = 1 from rfl]
    simp

/-- For the infinite cyclic group `Γ = Multiplicative ℤ` and a trivial representation `A`,
`H¹(Γ, A)` is canonically isomorphic to `A`. -/
noncomputable def cyclicH1TrivialEquiv (k : Type) [CommRing k] (A : Rep k (Multiplicative ℤ))
    [A.IsTrivial] : H1 A ≃ₗ[k] A :=
  (H1IsoOfIsTrivial A).toLinearEquiv.trans (cyclicHomEquiv k A)

/-- `H¹(ℤ, ℤ) ≅ ℤ`. -/
noncomputable def cyclicH1IntEquiv :
    H1 (Rep.trivial (k := ℤ) (G := Multiplicative ℤ) ℤ) ≃ₗ[ℤ] ℤ :=
  cyclicH1TrivialEquiv ℤ _

/-- `H¹(ℤ, ℚ) ≅ ℚ`. -/
noncomputable def cyclicH1RatEquiv :
    H1 (Rep.trivial (k := ℚ) (G := Multiplicative ℤ) ℚ) ≃ₗ[ℚ] ℚ :=
  cyclicH1TrivialEquiv ℚ _

/-- Every additive homomorphism from `ℚ` to `ℤ` vanishes. -/
theorem subsingleton_addMonoidHom_rat_int : Subsingleton (ℚ →+ ℤ) := by
  constructor
  intro f g
  ext q
  have hzero : ∀ h : ℚ →+ ℤ, h q = 0 := by
    intro h
    have hdiv : ∀ n : ℕ, 0 < n → h q = n * h (q / n) := by
      intro n hn
      have hq : (n : ℚ) * (q / n) = q := by
        field_simp [Nat.cast_ne_zero.mpr hn.ne']
      calc h q = h ((n : ℚ) * (q / n)) := by rw [hq]
        _ = n * h (q / n) := by
          have hq' : (n : ℚ) * (q / n) = n • (q / n) := by
            simp [nsmul_eq_mul]
          rw [hq']
          simpa [nsmul_eq_mul] using map_nsmul h n (q / n)
    by_contra hne
    let n : ℕ := (h q).natAbs + 1
    have hn : 0 < n := Nat.succ_pos _
    have hdvd : (n : ℤ) ∣ h q := ⟨h (q / n), by rw [hdiv n hn]⟩
    have hle : n ≤ (h q).natAbs := by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, Int.natAbs_mul]
      rcases eq_or_ne c 0 with rfl | hc0
      · exact (hne (by simp [hc])).elim
      · have hc1 : 1 ≤ c.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hc0)
        calc n = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * c.natAbs := Nat.mul_le_mul_left n hc1
    dsimp [n] at hle
    omega
  rw [hzero f, hzero g]

/-- There is a nonzero additive homomorphism from `ℚ` to `ℚ`, namely the identity. -/
theorem exists_ne_zero_addMonoidHom_rat_rat : ∃ f : ℚ →+ ℚ, f ≠ 0 := by
  refine ⟨AddMonoidHom.id ℚ, ?_⟩
  intro h
  have h1 : (AddMonoidHom.id ℚ) 1 = (0 : ℚ →+ ℚ) 1 := by rw [h]
  norm_num at h1

end TauCeti.Bianchi

end

end
