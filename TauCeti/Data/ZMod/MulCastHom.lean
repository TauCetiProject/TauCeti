/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.GroupTheory.Coset.Fiber

/-!
# Multiplication by `k` from `ZMod m` to `ZMod (m * k)`

For natural numbers `m`, `k` and `n = m * k`, multiplication by `k` is a well-defined additive
homomorphism `ZMod m →+ ZMod n`: the class of an integer `a` modulo `m` goes to the class of
`a * k` modulo `n`. Together with the reduction `ZMod.castHom : ZMod n →+* ZMod k` it forms, for
`k ≠ 0`, the short exact sequence of cyclic groups

```text
0 → ZMod m → ZMod n → ZMod k → 0
```

since multiplication by `k ≠ 0` is injective, the reduction is surjective, and the classes killed
by the reduction are exactly the multiples of `k` (for `k = 0` the multiplication is the zero map,
and only the exactness at `ZMod n` and the surjectivity survive). The multiplications compose, and
they commute with the reductions. The instance of interest is `m = pⁱ`, `k = pʲ`, `n = pⁱ⁺ʲ`, which
gives the sequences `0 → ℤ/pⁱ → ℤ/pⁱ⁺ʲ → ℤ/pʲ → 0` of the coefficient systems of `p`-adic
characters.

## Main definitions

* `ZMod.mulCastHom k h`: multiplication by `k`, `ZMod m →+ ZMod n`, for `h : m * k = n`.

## Main results

* `ZMod.mulCastHom_injective`: multiplication by `k ≠ 0` is injective.
* `ZMod.val_natCast_mul_val`: the residue `k x` modulo `m * k` of a residue `x` modulo `m` has
  value `k * x.val`.
* `ZMod.val_mulCastHom`: the same for the multiplication by `k`.
* `ZMod.intCast_natCast_mul_eq_mulCastHom`, `ZMod.val_intCast_natCast_mul`: the class modulo
  `m * k` of an integer `k a` is the multiple by `k` of the class of `a` modulo `m`, and its value
  is `k` times the value of `a` modulo `m`.
* `ZMod.castHom_mulCastHom_eq_mul`, `ZMod.cast_mulCastHom_eq_mul`: reducing `mulCastHom k h a`
  modulo `m` gives `a * k`.
* `ZMod.exact_mulCastHom_castHom`: exactness of `ZMod m → ZMod n → ZMod k`.
* `ZMod.mulCastHom_mulCastHom`: two successive multiplications compose to one.
* `ZMod.castHom_mulCastHom_eq_mulCastHom_castHom`: the reductions commute with the
  multiplications.
* `ZMod.natCard_ker_castHom`: for `k ≠ 0` the kernel of the reduction `ZMod n → ZMod k` has
  `Nat.card` equal to `m`; for `m ≠ 0` it has `m` elements.
* `ZMod.ncard_setOf_castHom_eq`: for `k ≠ 0` every fibre of the reduction `ZMod n → ZMod k` has
  `Set.ncard` equal to `m`; for `m ≠ 0` it has `m` elements.
* `ZMod.natCard_ker_compLeft_castHom`: the kernel of the coordinatewise reduction
  `(ZMod n)^σ → (ZMod k)^σ` has `Nat.card` equal to `m ^ |σ|`.
* `ZMod.castHom_eq_zero_iff_natCast_dvd`: that kernel consists of the multiples of `k`.
* `ZMod.natCast_mul_eq_zero_iff`: for `m ≠ 0` that kernel is the annihilator of `m`, so that
  multiplying by `m` and reducing modulo `k` detect the same classes.
* `ZMod.range_mulCastHom`: for `m ≠ 0` the multiples of `k` are the annihilator of `m`.
* `ZMod.ker_castHom_sq_eq_bot`: for `m ∣ k` that kernel is a square-zero ideal, so that
  `ZMod n → ZMod k` is a square-zero extension; for `pʳ⁺¹ → pʳ` with `r ≥ 1` this is the step
  in which Hensel-type lifting arguments over `ℤ/pʳ` take place.
* `ZMod.mul_eq_zero_of_castHom_eq_zero`: for `m ∣ k`, two residues modulo `n` that vanish modulo
  `k` have product zero.
* `ZMod.exact_nsmul_castHom`: for `d ∣ n`, the kernel of the reduction `ZMod n → ZMod d` is
  `d • ZMod n`.
* `ZMod.filter_castHom_eq_and_not_isUnit`: for a prime `k` not dividing `m`, the only non-unit
  modulo `n` reducing to a unit `t` modulo `m` is `k (k⁻¹ t)`.
-/

public section

namespace ZMod

variable {m n : ℕ} (k : ℕ) (h : m * k = n)

/-- **Multiplication by `k`, `ZMod m →+ ZMod n`** for `n = m * k`: the class of an integer `a`
modulo `m` goes to the class of `a * k` modulo `n`. -/
def mulCastHom : ZMod m →+ ZMod n :=
  ZMod.lift m ⟨zmultiplesHom (ZMod n) (k : ZMod n), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, h, natCast_self]⟩

/-- Multiplication by `k` on the class of an integer `a` is the class of `a * k`. -/
@[simp]
theorem mulCastHom_intCast (a : ℤ) : mulCastHom k h (a : ZMod m) = (a : ZMod n) * k := by
  rw [mulCastHom, lift_coe, zmultiplesHom_apply, zsmul_eq_mul]

/-- Multiplication by `k` sends a class to `k` times its cast, for any representative. -/
theorem mulCastHom_apply (a : ZMod m) : mulCastHom k h a = (a.cast : ZMod n) * k := by
  conv_lhs => rw [← intCast_zmod_cast a]
  rw [mulCastHom_intCast, intCast_cast]

/-- Multiplication by `k ≠ 0` is injective on `ZMod m`: if `m * k ∣ a * k` then `m ∣ a`. -/
theorem mulCastHom_injective (hk : k ≠ 0) : Function.Injective (mulCastHom k h) := by
  rw [mulCastHom, lift_injective]
  intro a ha
  have ha' : ((a * k : ℤ) : ZMod n) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast]
    simpa only [zmultiplesHom_apply, zsmul_eq_mul] using ha
  rw [intCast_zmod_eq_zero_iff_dvd, ← h, Nat.cast_mul,
    mul_dvd_mul_iff_right (by exact_mod_cast hk)] at ha'
  exact (intCast_zmod_eq_zero_iff_dvd a m).2 ha'

/-- The residue `k x` modulo `n = m * k` of a residue `x` modulo `m` has value `k * x.val`. -/
theorem val_natCast_mul_val {k : ℕ} (hn : n = m * k) (x : ZMod m) :
    ((k * x.val : ℕ) : ZMod n).val = k * x.val := by
  rcases n.eq_zero_or_pos with rfl | hpos
  · simp [ZMod.val_natCast]
  · have hm : 0 < m := Nat.pos_of_mul_pos_right (hn ▸ hpos)
    have hk : 0 < k := Nat.pos_of_mul_pos_left (hn ▸ hpos)
    have : NeZero m := ⟨hm.ne'⟩
    exact ZMod.val_natCast_of_lt (by
      rw [hn, mul_comm m]
      exact Nat.mul_lt_mul_of_pos_left x.val_lt hk)

/-- The value `(k a).val` of the multiple `k a` modulo `n = m * k` of `a` modulo `m` is
`k * a.val`. -/
@[simp]
theorem val_mulCastHom (a : ZMod m) : (mulCastHom k h a).val = k * a.val := by
  rcases eq_zero_or_neZero m with rfl | _
  · -- modulo `0`, the value is multiplicative
    obtain rfl : n = 0 := by simpa using h.symm
    obtain ⟨a, rfl⟩ := intCast_surjective a
    rw [mulCastHom_intCast, val_mul', val_natCast, Nat.mod_zero, mul_comm]
  · rw [mulCastHom_apply, cast_eq_val, ← Nat.cast_mul, mul_comm a.val, val_natCast_mul_val h.symm]

/-- The class modulo `n = m * k` of the integer `k a` is the multiple by `k` of the class of `a`
modulo `m`. -/
theorem intCast_natCast_mul_eq_mulCastHom (a : ℤ) :
    (((k : ℤ) * a : ℤ) : ZMod n) = mulCastHom k h (a : ZMod m) := by
  rw [mulCastHom_intCast, Int.cast_mul, Int.cast_natCast, mul_comm]

include h in
/-- The least nonnegative representative of the integer `k a` modulo `n = m * k` is `k` times that
of `a` modulo `m`. -/
theorem val_intCast_natCast_mul (a : ℤ) :
    (((k : ℤ) * a : ℤ) : ZMod n).val = k * (a : ZMod m).val := by
  rw [intCast_natCast_mul_eq_mulCastHom k h, val_mulCastHom]

/-- Multiplication by `1` is the identity. -/
@[simp]
theorem mulCastHom_one : mulCastHom 1 (mul_one m) = AddMonoidHom.id (ZMod m) :=
  AddMonoidHom.ext fun a ↦ by
    obtain ⟨a, rfl⟩ := intCast_surjective a
    rw [mulCastHom_intCast, Nat.cast_one, mul_one, AddMonoidHom.id_apply]

/-- Two successive multiplications, by `k` and then by `k₂`, compose to the multiplication by
`k * k₂`. The index equation of the composite is taken as a hypothesis, so that any proof of it
may be used. -/
theorem mulCastHom_mulCastHom {n₂ : ℕ} (k₂ : ℕ) (h₂ : n * k₂ = n₂) (h₁₂ : m * (k * k₂) = n₂)
    (a : ZMod m) : mulCastHom k₂ h₂ (mulCastHom k h a) = mulCastHom (k * k₂) h₁₂ a := by
  obtain ⟨a, rfl⟩ := intCast_surjective a
  rw [mulCastHom_intCast, ← Int.cast_natCast k, ← Int.cast_mul, mulCastHom_intCast,
    mulCastHom_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc]

/-- Multiplication by `k` is semilinear for the reduction `ZMod n → ZMod m`: scaling a class of
`ZMod m` by the reduction of `b : ZMod n` and then multiplying by `k` is scaling the result by
`b`. -/
theorem mulCastHom_castHom_mul (b : ZMod n) (a : ZMod m) :
    mulCastHom k h (castHom (Dvd.intro k h) (ZMod m) b * a) = b * mulCastHom k h a := by
  obtain ⟨a, rfl⟩ := intCast_surjective a
  obtain ⟨b, rfl⟩ := intCast_surjective b
  rw [map_intCast, ← Int.cast_mul, mulCastHom_intCast, mulCastHom_intCast, Int.cast_mul,
    mul_assoc]

-- Not `@[simp]`: Mathlib's simp lemma `ZMod.castHom_apply` rewrites the left-hand side to
-- `(mulCastHom k h a).cast` first, so the tagged lemma fails the `simpNF` linter; the simp normal
-- form is `cast_mulCastHom` below.
/-- The reduction modulo `k` kills the multiples of `k`. -/
theorem castHom_mulCastHom (a : ZMod m) :
    castHom (Dvd.intro_left m h) (ZMod k) (mulCastHom k h a) = 0 := by
  obtain ⟨a, rfl⟩ := intCast_surjective a
  rw [mulCastHom_intCast, map_mul, map_natCast, natCast_self, mul_zero]

/-- The cast of a multiple of `k` to `ZMod k` vanishes: the simp normal form of
`castHom_mulCastHom`. -/
@[simp]
theorem cast_mulCastHom (a : ZMod m) : ((mulCastHom k h a).cast : ZMod k) = 0 := by
  rw [← castHom_apply (h := Dvd.intro_left m h), castHom_mulCastHom]

-- Not `@[simp]`: Mathlib's simp lemma `ZMod.castHom_apply` rewrites the left-hand side to
-- `(mulCastHom k h a).cast` first, so the tagged lemma fails the `simpNF` linter; the simp normal
-- form is `cast_mulCastHom_eq_mul` below.
/-- Reducing `mulCastHom k h a` modulo `m` gives `a * k`. -/
theorem castHom_mulCastHom_eq_mul (a : ZMod m) :
    castHom (Dvd.intro k h) (ZMod m) (mulCastHom k h a) = a * k := by
  obtain ⟨a, rfl⟩ := intCast_surjective a
  rw [mulCastHom_intCast, map_mul, map_intCast, map_natCast]

/-- The cast of `mulCastHom k h a` to `ZMod m` is `a * k`: the simp normal form of
`castHom_mulCastHom_eq_mul`. -/
@[simp]
theorem cast_mulCastHom_eq_mul (a : ZMod m) : ((mulCastHom k h a).cast : ZMod m) = a * k := by
  rw [← castHom_apply (h := Dvd.intro k h), castHom_mulCastHom_eq_mul]

/-- **Exactness of `ZMod m → ZMod n → ZMod k`**: the classes modulo `n = m * k` killed by the
reduction modulo `k` are exactly the multiples of `k`. -/
theorem exact_mulCastHom_castHom :
    Function.Exact (mulCastHom k h) (castHom (Dvd.intro_left m h) (ZMod k)) := by
  intro y
  obtain ⟨b, rfl⟩ := intCast_surjective y
  rw [map_intCast, intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, (intCast_natCast_mul_eq_mulCastHom k h c).symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := intCast_surjective x
    have hx' : ((k * a : ℤ) : ZMod n) = b := by
      rw [intCast_natCast_mul_eq_mulCastHom k h]
      exact hx
    rw [intCast_eq_intCast_iff_dvd_sub] at hx'
    have hk : (k : ℤ) ∣ n := by exact_mod_cast Dvd.intro_left m h
    simpa using (hk.trans hx').add (dvd_mul_right (k : ℤ) a)

/-- The reductions commute with the multiplications: reducing `k * a` modulo `n'` is `k` times the
reduction of `a` modulo `m'`, for `m' * k = n'`. Both divisibilities are hypotheses, so that any
proofs of them may be used. -/
theorem castHom_mulCastHom_eq_mulCastHom_castHom {m' n' : ℕ} (h' : m' * k = n') (hm : m' ∣ m)
    (hn : n' ∣ n) (a : ZMod m) :
    castHom hn (ZMod n') (mulCastHom k h a) = mulCastHom k h' (castHom hm (ZMod m') a) := by
  obtain ⟨a, rfl⟩ := intCast_surjective a
  rw [mulCastHom_intCast, map_mul, map_intCast, map_natCast, map_intCast, mulCastHom_intCast]

/-- **The kernel of the reduction `ZMod n → ZMod k` has `Nat.card` equal to `m`** for
`n = m * k` and `k ≠ 0`: by exactness it is the image of the injective multiplication by `k` on
`ZMod m`. For `m ≠ 0` the kernel therefore has exactly `m` elements; for `m = 0` it is infinite
and both sides are `0`. -/
theorem natCard_ker_castHom (hk : k ≠ 0) :
    Nat.card (RingHom.ker (castHom (Dvd.intro_left m h) (ZMod k))) = m := by
  refine (Nat.card_congr ((Equiv.ofInjective _ (mulCastHom_injective k h hk)).trans
    (Equiv.subtypeEquivRight fun y => ?_))).symm.trans (Nat.card_zmod m)
  rw [RingHom.mem_ker]
  exact ((exact_mulCastHom_castHom k h) y).symm

/-- **The coordinatewise reduction `(ZMod n)^σ → (ZMod k)^σ` has `m ^ |σ|` elements in its
kernel** for `n = m * k` and `k ≠ 0`: its kernel is the product of `|σ|` copies of the kernel of
the reduction `ZMod n → ZMod k`. -/
theorem natCard_ker_compLeft_castHom (σ : Type*) [Fintype σ] (hk : k ≠ 0) :
    Nat.card ((castHom (Dvd.intro_left m h) (ZMod k)).toAddMonoidHom.compLeft σ).ker =
      m ^ Fintype.card σ := by
  have e : ((castHom (Dvd.intro_left m h) (ZMod k)).toAddMonoidHom.compLeft σ).ker ≃
      (σ → RingHom.ker (castHom (Dvd.intro_left m h) (ZMod k))) :=
    (Equiv.subtypeEquivRight fun v ↦ by
      simp only [AddMonoidHom.mem_ker, funext_iff, AddMonoidHom.compLeft_apply,
        Function.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Pi.zero_apply,
        RingHom.mem_ker]).trans Equiv.subtypePiEquivPi
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := σ),
    natCard_ker_castHom k h hk]

/-- **The kernel of the reduction `ZMod n → ZMod k` consists of the multiples of `k`** for
`n = m * k`: a class reduces to zero modulo `k` exactly when `k` divides it in `ZMod n`. -/
theorem castHom_eq_zero_iff_natCast_dvd (z : ZMod n) :
    castHom (Dvd.intro_left m h) (ZMod k) z = 0 ↔ (k : ZMod n) ∣ z := by
  constructor
  · intro hz
    obtain ⟨a, rfl⟩ := ((exact_mulCastHom_castHom k h) z).mp hz
    exact ⟨a.cast, by rw [mulCastHom_apply, mul_comm]⟩
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_natCast, natCast_self, zero_mul]

/-- **The kernel of the reduction `ZMod n → ZMod d` is `d • ZMod n`** for `d ∣ n`: the sequence
`ZMod n → ZMod n → ZMod d` of multiplication by `d` and the reduction is exact. -/
theorem exact_nsmul_castHom {d : ℕ} (hd : d ∣ n) :
    Function.Exact (d • AddMonoidHom.id (ZMod n)) (castHom hd (ZMod d)) := by
  obtain ⟨m, rfl⟩ := hd
  intro x
  rw [Set.mem_range]
  refine (castHom_eq_zero_iff_natCast_dvd d (mul_comm m d) x).trans
    ⟨fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨y, ?_⟩⟩
  · simp [hy, nsmul_eq_mul]
  · rw [← hy]
    simp [nsmul_eq_mul]

/-- **The kernel of the reduction `ZMod n → ZMod k` is the annihilator of `m`** for `n = m * k`
and `m ≠ 0`: `m * z` vanishes modulo `m * k` exactly when `z` vanishes modulo `k`. -/
theorem natCast_mul_eq_zero_iff (hm : m ≠ 0) (z : ZMod n) :
    (m : ZMod n) * z = 0 ↔ castHom (Dvd.intro_left m h) (ZMod k) z = 0 := by
  obtain ⟨a, rfl⟩ := intCast_surjective z
  rw [map_intCast, ← Int.cast_natCast, ← Int.cast_mul, intCast_zmod_eq_zero_iff_dvd,
    intCast_zmod_eq_zero_iff_dvd, ← h, Nat.cast_mul,
    mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hm)]

/-- **The multiples of `k` are the annihilator of `m`** for `n = m * k` and `m ≠ 0`: a class
modulo `n` is the multiple by `k` of a class modulo `m` exactly when `m` kills it. -/
theorem range_mulCastHom (hm : m ≠ 0) :
    Set.range (mulCastHom k h) = {z : ZMod n | (m : ZMod n) * z = 0} := by
  ext z
  exact ((exact_mulCastHom_castHom k h) z).symm.trans (natCast_mul_eq_zero_iff k h hm z).symm

/-- **The kernel of the reduction `ZMod n → ZMod k` squares to zero** for `n = m * k` with
`m ∣ k`: the product of two multiples of `k` is a multiple of `k * k`, which `n` divides. -/
theorem ker_castHom_sq_eq_bot (hmk : m ∣ k) :
    RingHom.ker (castHom (Dvd.intro_left m h) (ZMod k)) ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a, rfl⟩ := ((exact_mulCastHom_castHom k h) x).mp hx
  obtain ⟨b, rfl⟩ := ((exact_mulCastHom_castHom k h) y).mp hy
  have hkk : ((k * k : ℕ) : ZMod n) = 0 := by
    rw [natCast_eq_zero_iff, ← h]
    exact mul_dvd_mul_right hmk k
  rw [Ideal.mem_bot, mulCastHom_apply, mulCastHom_apply, mul_mul_mul_comm, ← Nat.cast_mul, hkk,
    mul_zero]

/-- Two residues modulo `n = m * k` with `m ∣ k` that both reduce to zero modulo `k` have product
zero. -/
theorem mul_eq_zero_of_castHom_eq_zero (hmk : m ∣ k) {x y : ZMod n}
    (hx : castHom (Dvd.intro_left m h) (ZMod k) x = 0)
    (hy : castHom (Dvd.intro_left m h) (ZMod k) y = 0) : x * y = 0 := by
  rw [← Ideal.mem_bot, ← ker_castHom_sq_eq_bot k h hmk, pow_two]
  exact Ideal.mul_mem_mul (RingHom.mem_ker.2 hx) (RingHom.mem_ker.2 hy)

/-- For `n = m * k` and `k ≠ 0`, every fibre of the reduction `ZMod n → ZMod k` has `Set.ncard`
equal to `m`: it is a translate of the kernel. For `m ≠ 0` it therefore has exactly `m` elements;
for `m = 0` it is infinite and both sides are `0`. Its `Finset` form, for nonzero
moduli, is `ZMod.card_filter_castHom_eq`. -/
theorem ncard_setOf_castHom_eq (hk : k ≠ 0) (y : ZMod k) :
    {x : ZMod n | castHom (Dvd.intro_left m h) (ZMod k) x = y}.ncard = m := by
  obtain ⟨x₀, hx₀⟩ := ZMod.ringHom_surjective (castHom (Dvd.intro_left m h) (ZMod k)) y
  have hfib := AddMonoidHom.card_fiber_eq_card_ker
    (castHom (Dvd.intro_left m h) (ZMod k) : ZMod n →+ ZMod k) (a := x₀) (b := y)
    (by simpa using hx₀)
  simp only [AddMonoidHom.coe_ofClass] at hfib
  rw [Set.ncard_ofPred, hfib]
  -- The additive kernel and the kernel ideal have the same elements.
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
    rw [AddMonoidHom.mem_ker, RingHom.mem_ker, AddMonoidHom.coe_ofClass])).trans
    (natCard_ker_castHom k h hk)

/-- **The non-unit in a fibre over a unit.** For a prime `k` not dividing `m`, `n = m * k` and a
unit `t` modulo `m`, exactly one residue modulo `n` reducing to `t` modulo `m` is not a unit: the
multiple `mulCastHom k h (k⁻¹ t)` of `k`, where `k⁻¹` is the inverse of `k` in `ZMod m`. -/
theorem filter_castHom_eq_and_not_isUnit [Fact k.Prime] [NeZero n]
    (hkm : k.Coprime m) (t : (ZMod m)ˣ) :
    ({y : ZMod n | castHom (Dvd.intro k h) (ZMod m) y = t ∧ ¬IsUnit y} : Finset _) =
      {mulCastHom k h ((k : ZMod m)⁻¹ * (t : ZMod m))} := by
  subst h
  have hk : k.Prime := Fact.out
  have hinv : (k : ZMod m) * (k : ZMod m)⁻¹ = 1 := coe_mul_inv_eq_one k hkm
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun y hy ↦ ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun hu ↦ ?_⟩
    · rw [castHom_mulCastHom_eq_mul, mul_comm, ← mul_assoc, hinv, one_mul]
    · have h0 := castHom_mulCastHom k rfl ((k : ZMod m)⁻¹ * (t : ZMod m))
      exact not_isUnit_zero (h0 ▸ hu.map (castHom (Dvd.intro_left m rfl) (ZMod k)))
  obtain ⟨-, hyt, hyu⟩ := Finset.mem_filter.1 hy
  -- The representative of `y` is prime to `m`, so it is divisible by `k`.
  have hym : y.val.Coprime m := by
    rw [← isUnit_iff_coprime, ← cast_eq_val, ← castHom_apply (h := Dvd.intro k rfl), hyt]
    exact t.isUnit
  have hky : castHom (Dvd.intro_left m rfl) (ZMod k) y = 0 := by
    rw [castHom_apply, cast_eq_val, natCast_eq_zero_iff]
    by_contra hnd
    refine hyu ?_
    rw [← natCast_zmod_val y, isUnit_iff_coprime]
    exact Nat.Coprime.mul_right hym (hk.coprime_iff_not_dvd.2 hnd).symm
  obtain ⟨a, rfl⟩ := (exact_mulCastHom_castHom k rfl y).1 hky
  rw [castHom_mulCastHom_eq_mul] at hyt
  rw [← hyt, mul_comm (k : ZMod m)⁻¹, mul_assoc, hinv, mul_one]

end ZMod
