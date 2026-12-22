/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientGroup
public import TauCeti.Algebra.Homology.BalancedTor.Cyclic
public import TauCeti.LinearAlgebra.Matrix.UpperTriangular.OffDiagonalIdeal

import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import TauCeti.Data.ZMod.Quotient.Group
import TauCeti.RingTheory.Flat.Balanced.Dimension
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# First computations of `Tor` over a ring

This file computes `Tor` of cyclic modules in two examples, from the formula
`Tor₁^A(A ⧸ I, A ⧸ K) ≃+ (I ∩ K) ⧸ I K` for a right ideal `I` and a left ideal `K`
(`TauCeti.nonempty_balancedTorOneQuotientEquiv`).

* **Abelian groups.** For nonzero integers `m` and `n`,
  `Tor₁^ℤ(ℤ ⧸ m, ℤ ⧸ n) ≃+ ℤ ⧸ gcd(m, n)`
  (`TauCeti.nonempty_balancedTorOneIntQuotientEquiv`), and `Tor₁^ℤ(ℤ ⧸ m, ℤ ⧸ n)` vanishes when
  `m = 0` or `n = 0` (`TauCeti.isZero_balancedTor_one_int_quotient`). Here
  `mℤ ∩ nℤ = lcm(m, n) ℤ` and the products generate `mnℤ` (`Int.closure_image2_mul_zmultiples`),
  and `lcm(m, n) ℤ ⧸ mnℤ` is cyclic of order `|mn| / lcm(m, n) = gcd(m, n)`
  (`Int.zmultiplesLcmQuotientEquiv`).
* **Upper triangular matrices.** Let `T` be the ring of upper triangular `2 × 2` matrices over a
  ring `A`, and `J` the ideal of matrices supported at the entry `(0, 1)`, generated both as a right
  and as a left ideal by the matrix unit `e = E₀₁`. For a field `A = k` this is the Jacobson radical
  of `T₂(k)`. Since `J² = 0`, `Tor₁^T(T ⧸ J, T ⧸ J) ≃+ J ⧸ J² = J ≃+ A`
  (`TauCeti.UpperTriangularTwo.nonempty_balancedTorOneEquiv`). As a left module, `J ≅ T E₀₀` is
  projective, so the left module `T ⧸ J` has projective dimension at most one
  (`TauCeti.UpperTriangularTwo.hasProjectiveDimensionLT_quotient`), and `Tor_{n+2}^T(N, T ⧸ J)`
  vanishes for every right module `N` (`TauCeti.UpperTriangularTwo.isZero_balancedTor_add_two`).

## References

* C. A. Weibel, *An introduction to homological algebra*, Cambridge Stud. Adv. Math. 38,
  Cambridge University Press, 1994: Calculation 3.1.1, p. 66, for `Tor₁^ℤ(ℤ ⧸ p, B)` as the
  `p`-torsion of `B`, and Exercise 3.1.3, p. 68, for `Tor₁^R(R ⧸ I, R ⧸ J) ≅ (I ∩ J) ⧸ I J`, with
  `Tor₁^R(R ⧸ I, R ⧸ I) ≅ I ⧸ I²` for a two-sided ideal `I`.
-/

public section

noncomputable section

open CategoryTheory Limits Matrix

universe u

namespace TauCeti

/-! ### Abelian groups -/

section Int

/-- `Tor₁^ℤ(ℤ ⧸ m, ℤ ⧸ n)` is `lcm(m, n) ℤ ⧸ mnℤ`: the cyclic formula, with `mℤ ∩ nℤ = lcm(m, n) ℤ`
and the products generating `mnℤ`. -/
private theorem nonempty_balancedTorOne_int_quotient_addEquiv (m n : ℤ) :
    Nonempty ((((BalancedTor ℤ ℤ 1).obj (ModuleCat.of ℤᵐᵒᵖ (ℤ ⧸ Submodule.span ℤᵐᵒᵖ {m}))).obj
        (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {n}))) ≃+
      ↥(AddSubgroup.zmultiples (m.lcm n : ℤ)) ⧸
        (AddSubgroup.zmultiples (m * n)).addSubgroupOf (AddSubgroup.zmultiples (m.lcm n : ℤ))) := by
  obtain ⟨e⟩ := nonempty_balancedTorOneQuotientEquiv ℤ (Submodule.span ℤᵐᵒᵖ {m}) (Ideal.span {n})
  have hI : (Submodule.span ℤᵐᵒᵖ {m}).toAddSubgroup = AddSubgroup.zmultiples m :=
    (toAddSubgroup_span_mulOpposite_singleton m).trans
      (Ideal.span_singleton_toAddSubgroup_eq_zmultiples m)
  have hK := Ideal.span_singleton_toAddSubgroup_eq_zmultiples n
  -- The cyclic formula is stated with both the subgroups and the underlying sets of the ideals.
  have hIs : ((Submodule.span ℤᵐᵒᵖ {m} : Submodule ℤᵐᵒᵖ ℤ) : Set ℤ) = AddSubgroup.zmultiples m :=
    congrArg SetLike.coe hI
  have hKs : ((Ideal.span {n} : Ideal ℤ) : Set ℤ) = AddSubgroup.zmultiples n :=
    congrArg SetLike.coe hK
  rw [hI, hK, hIs, hKs, Int.zmultiples_inf, Int.closure_image2_mul_zmultiples] at e
  exact ⟨e⟩

/-- **`Tor₁` of cyclic abelian groups.** For nonzero integers `m` and `n`,
`Tor₁^ℤ(ℤ ⧸ m, ℤ ⧸ n)` is cyclic of order `gcd(m, n)`. See Weibel, *An introduction to homological
algebra*, Calculation 3.1.1. -/
theorem nonempty_balancedTorOneIntQuotientEquiv {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Nonempty ((((BalancedTor ℤ ℤ 1).obj (ModuleCat.of ℤᵐᵒᵖ (ℤ ⧸ Submodule.span ℤᵐᵒᵖ {m}))).obj
      (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {n}))) ≃+ ZMod (m.gcd n)) :=
  let ⟨e⟩ := nonempty_balancedTorOne_int_quotient_addEquiv m n
  ⟨e.trans (Int.zmultiplesLcmQuotientEquiv hm hn)⟩

/-- `Tor₁^ℤ(ℤ ⧸ m, ℤ ⧸ n)` vanishes when `m = 0` or `n = 0`, since then `mℤ ∩ nℤ = 0`. -/
theorem isZero_balancedTor_one_int_quotient {m n : ℤ} (h : m = 0 ∨ n = 0) :
    IsZero (((BalancedTor ℤ ℤ 1).obj (ModuleCat.of ℤᵐᵒᵖ (ℤ ⧸ Submodule.span ℤᵐᵒᵖ {m}))).obj
      (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {n}))) := by
  obtain ⟨e⟩ := nonempty_balancedTorOne_int_quotient_addEquiv m n
  have hl : (m.lcm n : ℤ) = 0 := by
    rcases h with rfl | rfl <;> simp
  rw [hl, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.addSubgroupOf_bot_eq_top] at e
  have := QuotientAddGroup.subsingleton_quotient_top (G := ↥(⊥ : AddSubgroup ℤ))
  have := e.injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end Int

/-! ### Upper triangular `2 × 2` matrices -/

namespace UpperTriangularTwo

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A]

local notation "T" => blockTriangularSubalgebra R A (id : Fin 2 → Fin 2)

local notation "M₂" => Matrix (Fin 2) (Fin 2) A

/-- **Higher `Tor` over upper triangular matrices.** `Tor_{n+2}^T(N, T ⧸ T E₀₁)` vanishes for every
right module `N` over the ring `T` of upper triangular `2 × 2` matrices, whatever the ground
ring `S` of `Tor`. -/
theorem isZero_balancedTor_add_two (S : Type*) [CommRing S] [Algebra S T] {e : T}
    (he : (e : M₂) = single 0 1 1) (n : ℕ) (N : ModuleCat.{u} Tᵐᵒᵖ) :
    IsZero (((BalancedTor S T (n + 2)).obj N).obj (ModuleCat.of T (T ⧸ Ideal.span {e}))) := by
  have := hasProjectiveDimensionLT_quotient he
  have := hasFlatDimensionLT_of_hasProjectiveDimensionLT (ModuleCat.of T (T ⧸ Ideal.span {e})) 2
  exact HasFlatDimensionLT.isZero_balancedTor (n := 2) S (by omega) N

/-- **`Tor₁` over upper triangular matrices.** For the ring `T` of upper triangular `2 × 2`
matrices over `A` and the ideal `J` of matrices supported at the entry `(0, 1)`, generated by `E₀₁`
both as a right and as a left ideal, `Tor₁^T(T ⧸ J, T ⧸ J) ≃+ J ⧸ J² = J ≃+ A`, as `J² = 0`.
See Weibel, *An introduction to homological algebra*, Exercise 3.1.3. -/
theorem nonempty_balancedTorOneEquiv {e : T} (he : (e : M₂) = single 0 1 1) :
    Nonempty ((((BalancedTor ℤ T 1).obj (ModuleCat.of Tᵐᵒᵖ (T ⧸ Submodule.span Tᵐᵒᵖ {e}))).obj
      (ModuleCat.of T (T ⧸ Ideal.span {e}))) ≃+ A) := by
  obtain ⟨φ⟩ := nonempty_balancedTorOneQuotientEquiv T (Submodule.span Tᵐᵒᵖ {e}) (Ideal.span {e})
  set I := Submodule.span Tᵐᵒᵖ {e}
  set K := Ideal.span {e}
  have hI := mem_span_singleton_mulOpposite_iff he
  have hK := mem_span_singleton_iff he
  -- The products `a * b` with `a ∈ I` and `b ∈ K` vanish, so the subgroup they generate is zero.
  have hbot : (AddSubgroup.closure (Set.image2 (· * ·) (I : Set T) (K : Set T))).addSubgroupOf
      (I.toAddSubgroup ⊓ K.toAddSubgroup) = ⊥ := by
    refine AddSubgroup.addSubgroupOf_eq_bot.mpr
      (Disjoint.mono_left ((AddSubgroup.closure_le _).mpr ?_) disjoint_bot_left)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha := (hI a).mp ha
    have hb := (hK b).mp hb
    rw [SetLike.mem_coe, AddSubgroup.mem_bot]
    refine ext ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, ha.1, ha.2, hb.1, hb.2]
  -- The intersection `I ⊓ K` consists of the multiples of `E₀₁`, read off at the entry `(0, 1)`.
  let ψ : ↥(I.toAddSubgroup ⊓ K.toAddSubgroup) ≃+ A :=
    { toFun x := ((x : T) : M₂) 0 1
      invFun c := ⟨⟨single 0 1 c, blockTriangular_single (by decide) c⟩,
        (hI _).mpr (by simp), (hK _).mpr (by simp)⟩
      left_inv x := by
        have hx := (hI x.val).mp x.property.1
        exact Subtype.ext (ext (by simp [hx.1]) (by simp) (by simp [hx.2]))
      right_inv c := by simp
      map_add' x y := by simp }
  exact ⟨φ.trans ((QuotientAddGroup.quotientAddEquivOfEq hbot).trans
    (QuotientAddGroup.quotientBot.trans ψ))⟩

end UpperTriangularTwo

/-- Over a field `k`, `Tor₁^{T₂(k)}(T₂(k) ⧸ J, T₂(k) ⧸ J) ≃+ k` for the radical `J = k E₀₁` of the
algebra `T₂(k)` of upper triangular `2 × 2` matrices. -/
example (k : Type u) [Field k] :
    let T₂ := blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)
    let e : T₂ := ⟨single 0 1 1, blockTriangular_single (by decide) 1⟩
    Nonempty ((((BalancedTor ℤ T₂ 1).obj (ModuleCat.of T₂ᵐᵒᵖ (T₂ ⧸ Submodule.span T₂ᵐᵒᵖ {e}))).obj
      (ModuleCat.of T₂ (T₂ ⧸ Ideal.span {e}))) ≃+ k) :=
  UpperTriangularTwo.nonempty_balancedTorOneEquiv rfl

end TauCeti
