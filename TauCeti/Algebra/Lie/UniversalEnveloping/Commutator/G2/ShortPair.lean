/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Commutator.Basic
public import TauCeti.RingTheory.Nilpotent.RootString.G2.ShortPair

/-!
# The G₂ short-pair exponential relation from Lie brackets

For the roots `α, β, α + β, 2α + β, α + 2β` of a short pair, write `x, y, z, w, s` for the
corresponding vectors. The structure constants determine three additional exponential
parameters `2cuv`, `3du²v` and `3auv²`. Only the brackets `[x,w]`, `[x,s]` and `[y,s]` need
to vanish explicitly.

The Kostant and pinned Chevalley relations use this identity in a representation on a rational
vector space. More generally, the Lie algebra can have any commutative base ring. The divided
powers are taken in a rational algebra acting on a module, and the five families of divided
powers must preserve the additive subgroup `M`. The parameter ring may have any characteristic.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemma 15.
* R. W. Carter, *Simple Groups of Lie Type*, §4.2.
-/

public section

open UniversalEnvelopingAlgebra (ι)

namespace TauCeti.UniversalEnvelopingAlgebra

open Associative (dividedPower)

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable {B : Type*} [Ring B] [Algebra ℚ B]
variable {F : Type*} [FunLike F (UniversalEnvelopingAlgebra R L) B]
  [NonUnitalRingHomClass F (UniversalEnvelopingAlgebra R L) B]
variable {V : Type*} [AddCommGroup V] [Module B V]
variable {S : Type*} [SetLike S V] [AddSubgroupClass S V]
variable {A : Type*} [CommRing A] [Algebra ℤ A]

/-- The short-pair relation on `A ⊗[ℤ] M`, with the integer scalars absorbed into the parameters.
If either `x` or `y` has non-nilpotent image, both products vanish. -/
theorem baseChangeExp_mul_baseChangeExp_of_g2_short_pair_lie (ρ : F) (M : S)
    {x y z w s : L} {c d a : ℤ}
    (hxy : ⁅x, y⁆ = (2 * c) • z)
    (hxz : c • ⁅x, z⁆ = (3 * d) • w)
    (hzy : c • ⁅z, y⁆ = (3 * a) • s)
    (hxw : ⁅x, w⁆ = 0) (hxs : ⁅x, s⁆ = 0) (hys : ⁅y, s⁆ = 0)
    (hz : IsNilpotent (ρ (ι R z))) (hw : IsNilpotent (ρ (ι R w)))
    (hs : IsNilpotent (ρ (ι R s)))
    (hMx : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι R x)) • v ∈ M)
    (hMy : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι R y)) • v ∈ M)
    (hMz : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι R z)) • v ∈ M)
    (hMw : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι R w)) • v ∈ M)
    (hMs : ∀ n, ∀ v ∈ M, dividedPower n (ρ (ι R s)) • v ∈ M)
    (u v : A) :
    baseChangeExp (ρ (ι R x)) M hMx u * baseChangeExp (ρ (ι R y)) M hMy v =
      baseChangeExp (ρ (ι R y)) M hMy v *
        baseChangeExp (ρ (ι R z)) M hMz ((c : A) * (2 * u * v)) *
        baseChangeExp (ρ (ι R w)) M hMw ((d : A) * (3 * u ^ 2 * v)) *
        baseChangeExp (ρ (ι R s)) M hMs ((a : A) * (3 * u * v ^ 2)) *
        baseChangeExp (ρ (ι R x)) M hMx u := by
  by_cases hx : IsNilpotent (ρ (ι R x))
  case neg => rw [baseChangeExp_eq_zero_of_not_isNilpotent hx, zero_mul, mul_zero]
  by_cases hy : IsNilpotent (ρ (ι R y))
  case neg => simp only [baseChangeExp_eq_zero_of_not_isNilpotent hy, mul_zero, zero_mul]
  let E r := ρ (ι R r)
  have hxy' : E x * E y = E y * E x + 2 • (c • E z) := by
    rw [mul_eq_mul_add_zsmul_of_lie_eq ρ hxy, mul_zsmul, ← natCast_zsmul, Nat.cast_ofNat]
  have hxz' : E x * (c • E z) = (c • E z) * E x + 3 • (d • E w) :=
    mul_zsmul_eq_add_nsmul_of_zsmul_lie_eq ρ (n := 3) hxz
  have hzy' : (c • E z) * E y = E y * (c • E z) + 3 • (a • E s) := by
    simpa only [one_zsmul] using zsmul_mul_zsmul_eq_add_nsmul_of_zsmul_lie_eq ρ
      (p := c) (q := 1) (r := a) (n := 3) (by simpa only [mul_one, Nat.cast_ofNat] using hzy)
  have hxw' := (commute_of_lie_eq_zero ρ hxw).smul_right d
  have hxs' := (commute_of_lie_eq_zero ρ hxs).smul_right a
  have hys' := (commute_of_lie_eq_zero ρ hys).smul_right a
  -- Cancel 2 and 3 in the rational target, before base change.
  let : LieRing B := LieRing.ofAssociativeRing
  let : HasUniqueDiv B := HasUniqueDiv.of_module_rat B
  have bracket {p q t : B} (h : p * q = q * p + t) : ⁅p, q⁆ = t := by
    rw [Ring.lie_def, sub_eq_iff_eq_add', h]
  -- Jacobi gives [E y, 3d • E w] = 0 since E x commutes with a • E s.
  have hyw : Commute (E y) (d • E w) := by
    apply commute_iff_lie_eq.mpr
    apply (nsmul_eq_zero_iff_right (show 3 ≠ 0 by decide)).mp
    have h := lie_lie (E y) (E x) (c • E z)
    rw [← lie_skew (E y) (E x), bracket hxy', neg_lie, nsmul_lie, lie_self,
      bracket hxz', ← lie_skew (E y) (c • E z), bracket hzy', lie_neg,
      lie_nsmul, lie_nsmul, commute_iff_lie_eq.mp hxs'] at h
    simpa only [smul_zero, neg_zero, sub_zero] using h.symm
  -- Commuting with two elements implies commuting with their commutator.
  have central {p q r t : B} {n : ℕ} (hn : n ≠ 0) (hpq : p * q = q * p + n • r)
      (hp : Commute p t) (hq : Commute q t) : Commute r t := by
    rw [commute_iff_lie_eq, ← nsmul_eq_zero_iff_right hn, ← nsmul_lie,
      ← bracket hpq, lie_lie, commute_iff_lie_eq.mp hp, commute_iff_lie_eq.mp hq,
      lie_zero, lie_zero, sub_zero]
  have hzw := central (by decide) hxy' hxw' hyw
  have hzs := central (by decide) hxy' hxs' hys'
  have hws := central (by decide) hxz' hxs' hzs
  have hMcz := fun n => Associative.dividedPower_zsmul_smul_mem c _ M (hMz n)
  have hMdw := fun n => Associative.dividedPower_zsmul_smul_mem d _ M (hMw n)
  have hMas := fun n => Associative.dividedPower_zsmul_smul_mem a _ M (hMs n)
  rw [← baseChangeExp_zsmul c M hMz hMcz hz,
    ← baseChangeExp_zsmul d M hMw hMdw hw, ← baseChangeExp_zsmul a M hMs hMas hs]
  exact baseChangeExp_mul_baseChangeExp_of_g2_short_pair M hxy' hxz' hzy' hxw' hxs' hys'
    hzw hzs hws hx hy (hz.smul c) hMx hMy hMcz hMdw hMas u v

end TauCeti.UniversalEnvelopingAlgebra
