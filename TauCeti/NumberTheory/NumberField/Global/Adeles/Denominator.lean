/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Denominator
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Integer denominators of finite adeles of a number field

For a number field `K` with finite adeles `𝔸_f` and integral finite adeles `Ô`, a compact set of
finite adeles has a common denominator `b ∈ 𝓞_K`, a nonzero element with `a b ∈ Ô` for every `a`
in the set (`IsDedekindDomain.FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles_of_isCompact`).
The index `m = [𝓞_K : b 𝓞_K]` is a positive integer lying in `b 𝓞_K`, so `m a ∈ Ô` as well
(`NumberField.FiniteAdeleRing.exists_natCast_mul_mem_integralAdeles_of_isCompact`). A single
finite adele and finitely many finite adeles form compact sets, so the same holds for them
(`NumberField.FiniteAdeleRing.exists_natCast_mul_mem_integralAdeles` and
`NumberField.FiniteAdeleRing.exists_natCast_mul_forall_mem_integralAdeles`). In particular every
element of `(𝔸_f/Ô)ⁿ`, for finite `n`, is killed by a positive integer
(`NumberField.FiniteAdeleRing.exists_nsmul_adeleQuotient_eq_zero`), and any subgroup of the image
of `Ôⁿ` under a finite matrix over `𝔸_f` has finite quotient modulo integral vectors
(`NumberField.FiniteAdeleRing.finite_quotient_piIntegralAdeles_of_le_map_mulVec`).
-/

public section

namespace NumberField.FiniteAdeleRing

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing

variable {K : Type*} [Field K] [NumberField K]

/-- **A compact set of finite adeles has a common integer denominator**: some positive integer
`m` makes `m a` an integral finite adele for every `a` in the set. -/
theorem exists_natCast_mul_mem_integralAdeles_of_isCompact {s : Set 𝔸ᶠ[K]} (hs : IsCompact s) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ a ∈ s, (m : 𝔸ᶠ[K]) * a ∈ integralAdeles (𝓞 K) K := by
  obtain ⟨b, hb, hab⟩ := mul_nonZeroDivisor_mem_integralAdeles_of_isCompact (R := 𝓞 K) hs
  have hb0 : Ideal.span {b} ≠ ⊥ := by simpa using nonZeroDivisors.ne_zero hb
  -- the positive integer `[𝓞_K : b 𝓞_K]` is a multiple `c b` of `b`
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Submodule.natCast_cardQuot_mem (Ideal.span {b}))
  refine ⟨(Ideal.span {b}).cardQuot, (Ring.HasFiniteQuotients.cardQuot_pos _ hb0).ne',
    fun a ha ↦ ?_⟩
  have h_eq : ((Ideal.span {b}).cardQuot : 𝔸ᶠ[K]) * a =
      algebraMap (𝓞 K) 𝔸ᶠ[K] c * (a * algebraMap (𝓞 K) 𝔸ᶠ[K] b) := by
    rw [← map_natCast (algebraMap (𝓞 K) 𝔸ᶠ[K]), ← hc, map_mul]
    ring
  rw [h_eq]
  exact mul_mem ((integralAdeles (𝓞 K) K).algebraMap_mem c) (hab a ha)

/-- Some positive integer multiple of a finite adele is integral. -/
theorem exists_natCast_mul_mem_integralAdeles (a : 𝔸ᶠ[K]) :
    ∃ m : ℕ, m ≠ 0 ∧ (m : 𝔸ᶠ[K]) * a ∈ integralAdeles (𝓞 K) K := by
  obtain ⟨m, hm, hma⟩ := exists_natCast_mul_mem_integralAdeles_of_isCompact
    (isCompact_singleton (x := a))
  exact ⟨m, hm, hma a (Set.mem_singleton a)⟩

/-- Some positive integer multiple of each of finitely many finite adeles is integral, with one
integer for all of them. -/
theorem exists_natCast_mul_forall_mem_integralAdeles {κ : Type*} [Finite κ] (a : κ → 𝔸ᶠ[K]) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ k, (m : 𝔸ᶠ[K]) * a k ∈ integralAdeles (𝓞 K) K := by
  obtain ⟨m, hm, hma⟩ := exists_natCast_mul_mem_integralAdeles_of_isCompact
    (Set.finite_range a).isCompact
  exact ⟨m, hm, fun k ↦ hma _ ⟨k, rfl⟩⟩

/-- Every element of `(𝔸_f/Ô)ⁿ`, for finite `n`, is killed by a positive integer. -/
theorem exists_nsmul_adeleQuotient_eq_zero {κ : Type*} [Finite κ]
    (l : κ → AdeleQuotient (𝓞 K) K) : ∃ m : ℕ, m ≠ 0 ∧ m • l = 0 := by
  choose a ha using fun i ↦ Submodule.Quotient.mk_surjective _ (l i)
  obtain ⟨m, hm, h⟩ := exists_natCast_mul_forall_mem_integralAdeles a
  refine ⟨m, hm, ?_⟩
  rw [← funext ha]
  exact nsmul_mk_comp_eq_zero_iff.2 h

/-- Any subgroup of the image of `Ôⁿ` under a finite matrix over `𝔸ᶠ[K]` has finite quotient
modulo integral vectors. -/
theorem finite_quotient_piIntegralAdeles_of_le_map_mulVec {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n 𝔸ᶠ[K]) {L : AddSubgroup (m → 𝔸ᶠ[K])}
    (hL : L ≤ (piIntegralAdeles (𝓞 K) K n).map M.mulVecLin.toAddMonoidHom) :
    Finite (L ⧸ (piIntegralAdeles (𝓞 K) K m).addSubgroupOf L) := by
  obtain ⟨d, hd0, hd⟩ := exists_natCast_mul_forall_mem_integralAdeles
    (fun pq : m × n ↦ M pq.1 pq.2)
  have hd_unit : IsUnit (((d : integralAdeles (𝓞 K) K) : 𝔸ᶠ[K])) := by
    simpa only [SubringClass.coe_natCast] using TauCeti.isUnit_natCast_of_ne_zero K (A := 𝔸ᶠ[K]) hd0
  refine finite_quotient_piIntegralAdeles_of_mul_mem L (d : integralAdeles (𝓞 K) K) hd_unit
    fun x hx i ↦ ?_
  obtain ⟨x₀, hx₀, rfl⟩ := hL hx
  rw [SubringClass.coe_natCast, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine sum_mem fun j _ ↦ ?_
  rw [← mul_assoc]
  exact mul_mem (hd (i, j)) (mem_piIntegralAdeles.mp hx₀ j)

end NumberField.FiniteAdeleRing
