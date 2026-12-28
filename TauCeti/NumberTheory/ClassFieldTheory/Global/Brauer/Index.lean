/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BrauerGroup.Index
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Period
import Mathlib.Algebra.Field.Shrink
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Period
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Splitting
import TauCeti.NumberTheory.NumberField.LocalGlobal.FullLocalDegree

/-!
# Period equals index over a number field

Over every field the period of a central simple algebra, the order of its Brauer class, divides its
index, the degree of the division algebra in its class (`TauCeti.BrauerGroup.orderOf_mk_dvd_index`).
Over a number field `K` the two are equal (`BrauerGroup.orderOf_eq_index`).

Let `x` be a Brauer class of period `n`. It is enough to split `x` by an extension `L/K` of degree
`n`. Take `L` with local degree `n` at every place above the ramification set of `x`, and totally
complex if `n` is even (`TauCeti.NumberField.exists_forall_finrank_adicCompletion_eq`). Passing from
`K` to `L` multiplies the local invariants at the finite places by the local degrees, so they all
vanish over `L`. The invariants at the infinite places are killed by `2`; they vanish over `L`
because `n` is odd or `L` has no real place. By the Hasse principle `x` is split by `L`
(`TauCeti.ClassFieldTheory.exists_finrank_eq_and_brBaseChange_eq_zero`).

The period is the least common multiple of the denominators of the local invariants
(`TauCeti.BrauerGroup.orderOf_eq_lcm_finiteInvAt_infiniteInvAt`), hence so is the index. It also
follows that a class killed by `a ≥ 1` is the class of a central simple algebra of degree `a`.

## Main results

* `TauCeti.ClassFieldTheory.exists_finrank_eq_and_brBaseChange_eq_zero`: a Brauer class of a number
  field killed by `n ≥ 1` is split by an extension of degree `n`.
* `BrauerGroup.orderOf_eq_index` and `CSA.orderOf_mk_eq_index`: the period
  of a Brauer class of a number field, or of a central simple algebra, is its index.
* `BrauerGroup.index_eq_lcm_finiteInvAt_infiniteInvAt`: the index is the least common
  multiple of the orders of the local invariants.
* `BrauerGroup.exists_mk_eq_and_deg_eq_of_pow_eq_one`: a class killed by `a ≥ 1` has a
  representative of degree `a`.
* `TauCeti.ClassFieldTheory.exists_divisionAlgebra_of_br`: a Brauer class of a number field is the
  class of a central division algebra, unique up to isomorphism, whose dimension is the square of
  the period.

## References

* B. Poonen, *Rational Points on Varieties*, Theorem 1.5.36.
* J. S. Milne, *Class Field Theory*, Chapter VIII, §2.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped AdicCompletionExtension

universe u

namespace TauCeti.ClassFieldTheory

/-- **A Brauer class of a number field killed by `n ≥ 1` is split by an extension of degree `n`.**
The extension is not asserted to be Galois. -/
theorem exists_finrank_eq_and_brBaseChange_eq_zero (K : Type) [Field K] [NumberField K] {n : ℕ}
    (hn : n ≠ 0) (x : Br K) (hx : n • x = 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      Module.finrank K L = n ∧ brBaseChange K L x = 0 := by
  obtain ⟨L, _, _, _, hL, hloc, hreal⟩ :=
    NumberField.exists_forall_finrank_adicCompletion_eq K (brauerSupport K x) hn
  refine ⟨L, inferInstance, inferInstance, inferInstance, hL, ?_⟩
  have hxL : n • brBaseChange K L x = 0 := by rw [← map_nsmul, hx, map_zero]
  refine brBaseChange_eq_zero_of_dvd_finrank_adicCompletion K L hx
    (fun w hv ↦ (hloc _ hv w).symm.dvd) ?_
  intro w
  rcases Nat.even_or_odd n with heven | hodd
  · have := hreal heven
    exact infiniteInvAt_eq_zero_of_isComplex L w (IsTotallyComplex.isComplex w) _
  · -- The invariant at `w` is killed by the coprime integers `n` and `2`.
    have h2 := AddSubgroup.torsionBy.nsmul_iff.1
      (infiniteInvAt_mem_torsionBy_two L w (brBaseChange K L x))
    have hn' : n • infiniteInvAt L w (brBaseChange K L x) = 0 := by
      rw [← map_nsmul, hxL, map_zero]
    exact (nsmul_eq_zero_iff_of_coprime hodd.coprime_two_right).mp ⟨hn', h2⟩

end TauCeti.ClassFieldTheory

namespace TauCeti.BrauerGroup

open ClassFieldTheory

/-- The index divides the period for number fields in `Type`, where the local invariants are
defined. -/
private theorem index_dvd_orderOf_of_type {K : Type} [Field K] [NumberField K]
    (x : BrauerGroup.{0, 0} K) : x.index ∣ orderOf x := by
  induction x using BrauerGroup.inductionOn with
  | h A =>
  have hpos : orderOf (mk A) ≠ 0 :=
    ne_zero_of_dvd_ne_zero (Algebra.index_ne_zero K A) (orderOf_mk_dvd_index A)
  obtain ⟨L, _, _, _, hL, hsplit⟩ := exists_finrank_eq_and_brBaseChange_eq_zero K hpos
    (brauerGroupEquivBr K (.ofMul (mk A)))
    (by rw [← map_nsmul, ← ofMul_pow, pow_orderOf_eq_one, ofMul_one, map_zero])
  rw [BrauerGroup.index_mk, ← hL]
  exact ((brBaseChange_brauerGroupEquivBr_mk_eq_zero_iff A).mp hsplit).index_dvd_finrank

variable {K : Type u} [Field K]

/-- The divisibility `index ∣ period` transports from a number field in `Type` to an isomorphic
field in any universe. -/
private theorem index_dvd_orderOf_of_ringEquiv {K₀ : Type} [Field K₀] [NumberField K₀]
    (e : K₀ ≃+* K) (x : BrauerGroup.{u, u} K) : x.index ∣ orderOf x := by
  let U := ULift.{u} K₀
  let eU : U ≃+* K := ULift.ringEquiv.trans e
  let _ : Algebra U K := eU.toRingHom.toAlgebra
  let _ : Algebra K U := eU.symm.toRingHom.toAlgebra
  have : IsScalarTower K U K := .of_algebraMap_eq fun c ↦ (eU.apply_symm_apply c).symm
  -- `x` is the scalar extension to `K` of the class over `U` of a class `z` over `K₀`.
  obtain ⟨z, hz⟩ := (uliftEquiv.{0, u} K₀).surjective (baseChange K U x)
  have hx : baseChange U K (uliftEquiv.{0, u} K₀ z) = x := by
    rw [hz, ← MonoidHom.comp_apply, baseChange_comp, baseChange_self, MonoidHom.id_apply]
  have hzU : (uliftEquiv.{0, u} K₀ z).index ∣ z.index := by
    induction z using BrauerGroup.inductionOn with
    | h A =>
      rw [uliftEquiv_mk, BrauerGroup.index_mk, BrauerGroup.index_mk]
      exact Algebra.index_baseChange_dvd U
  calc x.index ∣ (uliftEquiv.{0, u} K₀ z).index :=
        (congrArg BrauerGroup.index hx).symm.dvd.trans (BrauerGroup.index_baseChange_dvd K _)
    _ ∣ orderOf z := hzU.trans (index_dvd_orderOf_of_type z)
    _ = orderOf (baseChange K U x) := by rw [← hz, MulEquiv.orderOf_eq]
    _ ∣ orderOf x := orderOf_map_dvd _ x

end TauCeti.BrauerGroup

namespace BrauerGroup

open TauCeti TauCeti.ClassFieldTheory
open TauCeti.BrauerGroup (mk orderOf_mk_dvd_index index_dvd_orderOf_of_ringEquiv)

variable {K : Type u} [Field K] [NumberField K]

/-- **Period equals index over a number field**: the order of a Brauer class of a number field is
the degree of its division algebra. -/
theorem orderOf_eq_index (x : BrauerGroup.{u, u} K) : orderOf x = x.index := by
  refine Nat.dvd_antisymm ?_ ?_
  · induction x using TauCeti.BrauerGroup.inductionOn with
    | h A => exact index_mk A ▸ orderOf_mk_dvd_index A
  · have : Small.{0} K := Module.Finite.small.{0} ℚ K
    have : NumberField (Shrink.{0} K) := .of_ringEquiv K _ (Shrink.ringEquiv K).symm
    exact index_dvd_orderOf_of_ringEquiv (Shrink.ringEquiv K) x

/-- **Representatives of prescribed degree.** A Brauer class of a number field killed by `a ≥ 1` is
the class of a central simple algebra of degree `a`. -/
theorem exists_mk_eq_and_deg_eq_of_pow_eq_one {x : BrauerGroup.{u, u} K} {a : ℕ} (ha : a ≠ 0)
    (hx : x ^ a = 1) : ∃ A : CSA.{u, u} K, mk A = x ∧ TauCeti.Algebra.deg K A = a :=
  exists_mk_eq_and_deg_eq_of_index_dvd ha
    (orderOf_eq_index x ▸ orderOf_dvd_of_pow_eq_one hx)

/-- **The index of a Brauer class of a number field is the least common multiple of the orders of
its local invariants**, at the finite places of its ramification set and at the infinite places. The
order of an element of `ℚ/ℤ` is its denominator. -/
theorem index_eq_lcm_finiteInvAt_infiniteInvAt {K : Type} [Field K] [NumberField K]
    (x : BrauerGroup.{0, 0} K) :
    x.index =
      ((brauerSupport K (brauerGroupEquivBr K (.ofMul x))).lcm fun v ↦
          addOrderOf (finiteInvAt K v (brauerGroupEquivBr K (.ofMul x)))).lcm
        (Finset.univ.lcm fun w ↦
          addOrderOf (infiniteInvAt K w (brauerGroupEquivBr K (.ofMul x)))) := by
  rw [← orderOf_eq_index, TauCeti.BrauerGroup.orderOf_eq_lcm_finiteInvAt_infiniteInvAt]

end BrauerGroup

namespace CSA

variable {K : Type u} [Field K] [NumberField K]

/-- **Period equals index over a number field**: the order of the Brauer class of a
finite-dimensional central simple algebra over a number field is its index. -/
theorem orderOf_mk_eq_index (A : CSA.{u, u} K) :
    orderOf (TauCeti.BrauerGroup.mk A) = TauCeti.Algebra.index K A :=
  (BrauerGroup.orderOf_eq_index _).trans (BrauerGroup.index_mk A)

/-- The additive order of the cohomological Brauer class of a central simple algebra
over a number field equals its index. -/
theorem addOrderOf_brauerGroupEquivBr_mk_eq_index (A : CSA.{u, u} K) :
    addOrderOf (TauCeti.ClassFieldTheory.brauerGroupEquivBr K
      (.ofMul (TauCeti.BrauerGroup.mk A))) = TauCeti.Algebra.index K A := by
  rw [AddEquiv.addOrderOf_eq, addOrderOf_ofMul_eq_orderOf, orderOf_mk_eq_index]

end CSA

namespace TauCeti.ClassFieldTheory

/-- **The division algebra of a Brauer class of a number field.** Each class `x` is the class of a
central division algebra. Its dimension is the square of the order of `x`, and it is unique up to
isomorphism. -/
theorem exists_divisionAlgebra_of_br {K : Type u} [Field K] [NumberField K] (x : Br K) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra K D) (_ : Algebra.IsCentral K D)
      (_ : FiniteDimensional K D),
      brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K D))) = x ∧
      Module.finrank K D = addOrderOf x ^ 2 ∧
      ∀ (E : Type u) [DivisionRing E] [Algebra K E] [Algebra.IsCentral K E] [FiniteDimensional K E],
        brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K E))) = x → Nonempty (E ≃ₐ[K] D) := by
  obtain ⟨D, _, _, _, _, hD⟩ :=
    BrauerGroup.exists_eq_mk_centralDivisionRing K ((brauerGroupEquivBr K).symm x).toMul
  have hx : brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K D))) = x := by
    rw [← hD, ofMul_toMul, AddEquiv.apply_symm_apply]
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, hx, ?_, ?_⟩
  · rw [← hx, CSA.addOrderOf_brauerGroupEquivBr_mk_eq_index]
    exact ((congrArg (· ^ 2) (Algebra.index_eq_deg_of_divisionRing (K := K) D)).trans
      (Algebra.deg_sq K D)).symm
  · intro E _ _ _ _ hE
    exact BrauerGroup.nonempty_algEquiv_of_mk_eq_mk
      (Additive.ofMul.injective ((brauerGroupEquivBr K).injective (hE.trans hx.symm)))

end TauCeti.ClassFieldTheory
