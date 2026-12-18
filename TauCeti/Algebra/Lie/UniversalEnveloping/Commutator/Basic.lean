/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
public import TauCeti.RingTheory.Nilpotent.ChevalleyCommutator

/-!
# Integral exponential relations from Lie brackets

The Kostant and pinned Chevalley root subgroups share two exponential identities. A
multiplicative map out of an enveloping algebra preserves commuting pairs of generators.
For the single-term relation we also need additivity to transport the structure constant.

The Lie algebra may have any commutative base ring. Divided powers are taken in the target
`ℚ`-algebra acting on a module, and only the divided powers of the indicated generators need
preserve the additive subgroup `M`. The resulting exponentials act on `A ⊗[ℤ] M`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 15.
-/

public section

open UniversalEnvelopingAlgebra (ι)

namespace TauCeti.UniversalEnvelopingAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable {B : Type*} [Ring B] [Algebra ℚ B]
variable {F : Type*} [FunLike F (UniversalEnvelopingAlgebra R L) B]
variable {V : Type*} [AddCommGroup V] [Module B V]
variable {S : Type*} [SetLike S V] [AddSubgroupClass S V]
-- Allow the parameter ring to carry its own ℤ-algebra structure, as in CommAlgCat.
variable {A : Type*} [CommRing A] [Algebra ℤ A]

/-- Integral exponentials of Lie-commuting vectors commute after scalar extension. -/
theorem commute_baseChangeExp_of_lie_eq_zero
    [MulHomClass F (UniversalEnvelopingAlgebra R L) B] (ρ : F) (M : S)
    {x y : L} (hxy : ⁅x, y⁆ = 0)
    (hMx : ∀ n, ∀ v ∈ M, Associative.dividedPower n (ρ (ι R x)) • v ∈ M)
    (hMy : ∀ n, ∀ v ∈ M, Associative.dividedPower n (ρ (ι R y)) • v ∈ M)
    (u v : A) :
    Commute (baseChangeExp (ρ (ι R x)) M hMx u)
      (baseChangeExp (ρ (ι R y)) M hMy v) := by
  have h := commute_of_lie_eq_zero (RingHom.id (UniversalEnvelopingAlgebra R L)) hxy
  exact commute_baseChangeExp M (h.map ρ) hMx hMy u v

/-- If `⁅x, y⁆ = c • z` and `z` commutes with both `x` and `y`, the single-term exponential
relation absorbs `c` into the parameter of the third exponential. Only when `c = 0` do we
require the image of `z` to be nilpotent. -/
theorem baseChangeExp_mul_baseChangeExp_of_lie_eq
    [NonUnitalRingHomClass F (UniversalEnvelopingAlgebra R L) B] (ρ : F) (M : S)
    {x y z : L} {c : ℤ}
    (hxy : ⁅x, y⁆ = c • z) (hxz : ⁅x, z⁆ = 0) (hyz : ⁅y, z⁆ = 0)
    (hz : c = 0 → IsNilpotent (ρ (ι R z)))
    (hMx : ∀ n, ∀ v ∈ M, Associative.dividedPower n (ρ (ι R x)) • v ∈ M)
    (hMy : ∀ n, ∀ v ∈ M, Associative.dividedPower n (ρ (ι R y)) • v ∈ M)
    (hMz : ∀ n, ∀ v ∈ M, Associative.dividedPower n (ρ (ι R z)) • v ∈ M)
    (u v : A) :
    baseChangeExp (ρ (ι R x)) M hMx u *
        baseChangeExp (ρ (ι R y)) M hMy v =
      baseChangeExp (ρ (ι R y)) M hMy v *
        baseChangeExp (ρ (ι R z)) M hMz ((c : A) * (u * v)) *
        baseChangeExp (ρ (ι R x)) M hMx u := by
  have hcomm := mul_eq_mul_add_zsmul_of_lie_eq ρ hxy
  have hxcz := (commute_of_lie_eq_zero ρ hxz).smul_right c
  have hycz := (commute_of_lie_eq_zero ρ hyz).smul_right c
  by_cases hx : IsNilpotent (ρ (ι R x))
  · have hnil : IsNilpotent (ρ (ι R z)) := by
      by_cases hc : c = 0
      · exact hz hc
      -- The commutator is nilpotent, and we can divide by c in the rational target.
      have hcQ : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc
      let : HasUniqueDiv B := .of_module_rat B
      have h := (Associative.isNilpotent_of_commutator_eq hcomm hycz hx).smul ((c : ℚ)⁻¹)
      simpa only [← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ hcQ] using h
    have hcM := fun n => Associative.dividedPower_zsmul_smul_mem c _ M (hMz n)
    rw [← baseChangeExp_zsmul c M hMz hcM hnil]
    exact baseChangeExp_mul_baseChangeExp_of_commutator_eq M hcomm hxcz hycz hMx hMy hcM u v
  · rw [baseChangeExp_eq_zero_of_not_isNilpotent hx, zero_mul, mul_zero]

end TauCeti.UniversalEnvelopingAlgebra
