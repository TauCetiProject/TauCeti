/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Adjoin.Tower
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent

/-!
# The subalgebra of `p ^ n`-th powers over a perfect ring

Let `k` be a perfect commutative ring of exponential characteristic `p` and `A` a commutative
`k`-algebra of the same exponential characteristic. The `p ^ n`-th powers of elements of `A` form
a subring, the range of the iterated Frobenius `iterateFrobenius A p n`. Since every element of
`k` is a `p ^ n`-th power, this subring contains the image of `k`: it is a `k`-subalgebra
`TauCeti.iterateFrobeniusRange k A p n` of `A`, although the Frobenius of `A` is not `k`-linear.

The algebra `A` is integral over its subalgebra of `p ^ n`-th powers. If `A` is of finite type
over a Noetherian `k`, then so is the subalgebra, by the Artin–Tate lemma. If the nilradical of
`A` is nilpotent, for instance if `A` is Noetherian, then the subalgebra of `p ^ n`-th powers is
reduced for all large `n`: a nilpotent `p ^ n`-th power `y ^ p ^ n` has `y` in the nilradical, so
it vanishes once `p ^ n` exceeds the nilpotency index of the nilradical.

For a group scheme `G = Spec A` of finite type over a perfect field this is the coordinate ring
of the image of the `n`-fold Frobenius of `G`, a reduced quotient of `G` by an infinitesimal
subgroup.

## Main declarations

* `TauCeti.iterateFrobeniusRange`: the subalgebra of `p ^ n`-th powers.
* `TauCeti.isReduced_iterateFrobeniusRange`: it is reduced when `p ^ n` is at least the
  nilpotency index of the nilradical; `TauCeti.exists_isReduced_iterateFrobeniusRange` is the
  Noetherian case.
* `TauCeti.finiteType_iterateFrobeniusRange`: it is of finite type when `A` is.
* `TauCeti.pow_mem_range_map_iterateFrobeniusRange`: the `p ^ n`-th power of a tensor lies in the
  image of the tensor product of the subalgebras of `p ^ n`-th powers.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes* (1979), §14.2 and Exercise 14.5.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 2, section on the Frobenius map.
-/

public section

open scoped TensorProduct

namespace TauCeti

section Semiring

variable (k A : Type*) [CommSemiring k] [CommSemiring A] [Algebra k A] (p n : ℕ)
  [ExpChar k p] [PerfectRing k p] [ExpChar A p]

/-- The subalgebra of `p ^ n`-th powers of an algebra `A` over a perfect ring `k` of exponential
characteristic `p`: the range of the `n`-fold Frobenius of `A`. It contains the image of `k`
because every element of `k` is a `p ^ n`-th power. -/
def iterateFrobeniusRange : Subalgebra k A where
  __ := (iterateFrobenius A p n).rangeS
  algebraMap_mem' c := ⟨algebraMap k A ((iterateFrobeniusEquiv k p n).symm c), by
    rw [← RingHom.map_iterateFrobenius, ← coe_iterateFrobeniusEquiv,
      RingEquiv.apply_symm_apply]⟩

variable {k A p n}

/-- An element lies in the subalgebra of `p ^ n`-th powers exactly when it is a `p ^ n`-th
power. -/
@[simp]
theorem mem_iterateFrobeniusRange {x : A} :
    x ∈ iterateFrobeniusRange k A p n ↔ ∃ y : A, y ^ p ^ n = x :=
  Iff.rfl

variable (k n) in
/-- Every `p ^ n`-th power lies in the subalgebra of `p ^ n`-th powers. -/
theorem pow_mem_iterateFrobeniusRange (y : A) : y ^ p ^ n ∈ iterateFrobeniusRange k A p n :=
  ⟨y, rfl⟩

/-- The `p ^ n`-th power of a tensor lies in the image of the tensor product of the subalgebras
of `p ^ n`-th powers. For a bialgebra this makes the subalgebra of `p ^ n`-th powers stable under
comultiplication. -/
theorem pow_mem_range_map_iterateFrobeniusRange {B : Type*} [CommSemiring B] [Algebra k B]
    [ExpChar B p] [ExpChar (A ⊗[k] B) p] (t : A ⊗[k] B) :
    t ^ p ^ n ∈ LinearMap.range (TensorProduct.map
      (Subalgebra.toSubmodule (iterateFrobeniusRange k A p n)).subtype
      (Subalgebra.toSubmodule (iterateFrobeniusRange k B p n)).subtype) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_pow]
    exact ⟨⟨a ^ p ^ n, pow_mem_iterateFrobeniusRange k n a⟩ ⊗ₜ[k]
      ⟨b ^ p ^ n, pow_mem_iterateFrobeniusRange k n b⟩, rfl⟩
  | add s t hs ht =>
    rw [add_pow_expChar_pow]
    exact add_mem hs ht

end Semiring

section Ring

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {p n : ℕ}
  [ExpChar k p] [PerfectRing k p] [ExpChar A p]

/-- The subalgebra of `p ^ n`-th powers is reduced as soon as `p ^ n` is at least the nilpotency
index of the nilradical. -/
theorem isReduced_iterateFrobeniusRange {N : ℕ} (hN : nilradical A ^ N = 0) (hn : N ≤ p ^ n) :
    IsReduced (iterateFrobeniusRange k A p n) := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := mem_iterateFrobeniusRange.mp x.property
  have hx' : IsNilpotent (y ^ p ^ n) := hy ▸ hx.map (iterateFrobeniusRange k A p n).val
  exact Subtype.ext (hy.symm.trans (Ideal.pow_eq_zero_of_mem hN hn (mem_nilradical.mpr hx'.of_pow)))

variable (k A p) in
/-- For a Noetherian algebra `A` of exponential characteristic `p > 1` over a perfect ring, the
subalgebra of `p ^ n`-th powers is reduced for some `n`. -/
theorem exists_isReduced_iterateFrobeniusRange [IsNoetherianRing A] (hp : 1 < p) :
    ∃ n, IsReduced (iterateFrobeniusRange k A p n) := by
  obtain ⟨N, hN⟩ := IsNoetherianRing.isNilpotent_nilradical A
  exact ⟨N, isReduced_iterateFrobeniusRange hN (Nat.lt_pow_self hp).le⟩

/-- An algebra is integral over its subalgebra of `p ^ n`-th powers. -/
instance isIntegral_iterateFrobeniusRange :
    Algebra.IsIntegral (iterateFrobeniusRange k A p n) A :=
  ⟨fun x ↦ .of_pow (pow_pos (expChar_pos A p) n)
    (isIntegral_algebraMap (x := (⟨x ^ p ^ n, pow_mem_iterateFrobeniusRange k n x⟩ :
      iterateFrobeniusRange k A p n)))⟩

/-- The subalgebra of `p ^ n`-th powers of an algebra of finite type over a perfect Noetherian
ring is of finite type, by the Artin–Tate lemma. -/
instance finiteType_iterateFrobeniusRange [IsNoetherianRing k] [Algebra.FiniteType k A] :
    Algebra.FiniteType k (iterateFrobeniusRange k A p n) := by
  have : Algebra.FiniteType (iterateFrobeniusRange k A p n) A :=
    .of_restrictScalars_finiteType k _ _
  have : Module.Finite (iterateFrobeniusRange k A p n) A := Algebra.IsIntegral.finite
  exact ⟨fg_of_fg_of_fg k _ A Algebra.FiniteType.out Module.Finite.fg_top Subtype.val_injective⟩

end Ring

end TauCeti
