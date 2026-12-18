/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Index
import Mathlib.Algebra.Field.Shrink
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.LocalGlobal.FullLocalDegree

/-!
# Division algebras split at infinity

Prescribing opposite invariants of order `a` at two finite places gives a central division
algebra of degree `a` split at every infinite place. Such algebras give inner forms of
the special linear group with the same archimedean factors as the split group.

The finite-place argument uses the local-degree criterion from
`TauCeti.ClassFieldTheory.brBaseChange_eq_zero_of_dvd_local_degrees`.
The comparison `TauCeti.ClassFieldTheory.brauerGroupEquivBr_baseChange` concerns finite
extensions. To deduce splitting over a real completion, we find a finite splitting field
inside it, with full local degree at the support of the prescribed invariants.

## References

* A. Borel, *Cohomologie de SLₙ et valeurs de fonctions zêta aux points entiers* (1977),
  Lemma 2.2.
* B. Poonen, *Rational Points on Varieties* (2017), Theorem 1.5.36.
-/

public section

open IsDedekindDomain NumberField
open scoped TensorProduct

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- A central simple algebra whose cohomological invariants vanish at all infinite places
splits over every archimedean completion. -/
theorem isSplittingField_of_forall_infiniteInvAt_eq_zero
    (D : Type) [Ring D] [Algebra K D] [Algebra.IsCentral K D] [IsSimpleRing D]
    [FiniteDimensional K D]
    (hinf : ∀ w, infiniteInvAt K w
      (brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K D)))) = 0)
    (w : InfinitePlace K) : Algebra.IsSplittingField K D w.Completion := by
  generalize hx : brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K D))) = x at hinf
  rcases w.isReal_or_isComplex with hw | hw
  · have hn : addOrderOf x ≠ 0 := by
      rw [← hx, AddEquiv.addOrderOf_eq, addOrderOf_ofMul_eq_orderOf, CSA.orderOf_mk_eq_index]
      exact Algebra.index_ne_zero K _
    obtain ⟨L, _, -, hloc⟩ :=
      NumberField.exists_intermediateField_finrank_adicCompletion_eq (brauerSupport K x) hn hw
    have hsplit : brBaseChange K L x = 0 := by
      refine brBaseChange_eq_zero_of_dvd_local_degrees K L (addOrderOf_nsmul_eq_zero x)
        (fun u hu ↦ (hloc _ hu u).symm.dvd) ?_
      intro u
      let v := u.comap (algebraMap K L)
      let := AbsoluteValue.Completion.algebraOfLiesOver v.val u.val
      rw [infiniteInvAt_eq_zero_iff, brBaseChange_brBaseChange,
        ← brBaseChange_brBaseChange K v.Completion, (infiniteInvAt_eq_zero_iff K v x).1 (hinf v),
        map_zero]
    rw [← hx, brBaseChange_eq_brRes K L IsSepClosed.lift, ← brauerGroupEquivBr_baseChange,
      map_eq_zero_iff _ (brauerGroupEquivBr L).injective, ofMul_eq_zero] at hsplit
    exact Algebra.IsSplittingField.of_isScalarTower K D L
      ((BrauerGroup.mk_mem_ker_baseChange_iff_isSplittingField K L).1 hsplit) _
  · have : IsAlgClosed w.Completion :=
      IsAlgClosed.of_ringEquiv ℂ _ (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm
    exact Algebra.isSplittingField_of_isSepClosed K D _

/-- A zero-sum family of finite invariants supported on `S` is realized by a central division
algebra split at infinity. Its degree is the least common multiple of their orders. -/
theorem exists_divisionAlgebra_of_sum_eq_zero (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f : HeightOneSpectrum (𝓞 K) → AddCircle (1 : ℚ)) (hS : ∀ v ∉ S, f v = 0)
    (hsum : ∑ v ∈ S, f v = 0) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra K D) (_ : Algebra.IsCentral K D)
      (_ : FiniteDimensional K D),
      Module.finrank K D = (S.lcm fun v ↦ addOrderOf (f v)) ^ 2 ∧
      (∀ v, finiteInvAt K v (brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K D)))) = f v) ∧
      (∀ w, infiniteInvAt K w (brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K D)))) = 0) ∧
      ∀ w : InfinitePlace K, Algebra.IsSplittingField K D w.Completion := by
  obtain ⟨x, hfin, hinf⟩ := exists_br_of_sum_eq_zero K S f hS (fun _ ↦ 0)
    (fun _ _ ↦ zero_mem _) (fun _ _ ↦ rfl) (by simp [hsum])
  obtain ⟨D, _, _, _, _, hD⟩ :=
    BrauerGroup.exists_eq_mk_centralDivisionRing K ((brauerGroupEquivBr K).symm x).toMul
  have hx : brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K D))) = x := by
    rw [← hD, ofMul_toMul, AddEquiv.apply_symm_apply]
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, ?_, by rwa [hx],
    by rwa [hx], isSplittingField_of_forall_infiniteInvAt_eq_zero D (by rwa [hx])⟩
  have hord : addOrderOf x = S.lcm fun v ↦ addOrderOf (f v) := by
    refine Nat.dvd_antisymm ?_
      (Finset.lcm_dvd fun v _ ↦ by rw [← hfin]; exact addOrderOf_map_dvd _ x)
    rw [addOrderOf_eq_lcm_finiteInvAt_infiniteInvAt]
    refine Nat.lcm_dvd (Finset.lcm_dvd fun v hv ↦ ?_) (Finset.lcm_dvd fun w _ ↦ ?_)
    · rw [hfin]
      exact Finset.dvd_lcm (by
        by_contra hvS
        exact (mem_brauerSupport K).1 hv ((hfin v).trans (hS v hvS)))
    · simp [hinf]
  rw [← hord, ← hx, AddEquiv.addOrderOf_eq, addOrderOf_ofMul_eq_orderOf,
    CSA.orderOf_mk_eq_index]
  exact ((congrArg (· ^ 2) (Algebra.index_eq_deg_of_divisionRing (K := K) D)).trans
    (Algebra.deg_sq K D)).symm

end TauCeti.ClassFieldTheory

namespace TauCeti.NumberField

open ClassFieldTheory

private theorem exists_divisionAlgebra_split_at_infinity_of_type
    (K : Type) [Field K] [NumberField K] (a : ℕ) (ha : 1 ≤ a) :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra K D) (_ : Algebra.IsCentral K D)
      (_ : FiniteDimensional K D), Module.finrank K D = a ^ 2 ∧
      ∀ w : InfinitePlace K, Algebra.IsSplittingField K D w.Completion := by
  classical
  obtain ⟨v, w, hvw⟩ := exists_pair_ne (HeightOneSpectrum (𝓞 K))
  let r : AddCircle (1 : ℚ) := ↑(1 / (a : ℚ))
  have hr : addOrderOf r = a := AddCircle.addOrderOf_period_div ha
  let f := fun u ↦ if u = v then r else if u = w then -r else 0
  have hf : ∀ u ∉ ({v, w} : Finset _), f u = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, f]
    grind
  obtain ⟨D, _, _, _, _, hd, -, -, hs⟩ := exists_divisionAlgebra_of_sum_eq_zero {v, w} f hf
    (by simp [f, hvw, hvw.symm])
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, ?_, hs⟩
  simpa [Finset.lcm_insert, f, hvw.symm, hr] using hd

universe u

/-- **Division algebras split at infinity in every positive degree** (Borel, Lemma 2.2).
For every number field `K` and every `a ≥ 1` there is a central division algebra of dimension
`a²` over `K` split by each archimedean completion, real or complex. -/
theorem exists_divisionAlgebra_split_at_infinity (K : Type u) [Field K] [NumberField K]
    (a : ℕ) (ha : 1 ≤ a) :
    ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra K D) (_ : Algebra.IsCentral K D)
      (_ : FiniteDimensional K D), Module.finrank K D = a ^ 2 ∧
      ∀ w : InfinitePlace K, Algebra.IsSplittingField K D w.Completion := by
  -- Local invariants live in universe zero. Extend scalars back along a field isomorphism.
  have : Small.{0} K := Module.Finite.small.{0} ℚ K
  let F := Shrink.{0} K
  let e : F ≃+* K := Shrink.ringEquiv K
  have : NumberField F := .of_ringEquiv K _ e.symm
  let : Algebra F K := e.toRingHom.toAlgebra
  obtain ⟨D, _, _, _, _, hd, hs⟩ := exists_divisionAlgebra_split_at_infinity_of_type F a ha
  let e' : F ≃ₐ[F] K := AlgEquiv.ofBijective (Algebra.ofId F K) e.bijective
  let E := K ⊗[F] D
  let iso : E ≃ₐ[F] D := (Algebra.TensorProduct.congr e'.symm (AlgEquiv.refl (R := F)
    (A₁ := D))).trans (Algebra.TensorProduct.lid F D)
  have : IsDomain E := iso.toMulEquiv.isDomain
  let : DivisionRing E := divisionRingOfFiniteDimensional K E
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance,
    (Module.finrank_baseChange (R := K) (S := F) (M' := D)).trans hd, fun w ↦ ?_⟩
  let v := w.comap (algebraMap F K)
  let := AbsoluteValue.Completion.algebraOfLiesOver v.val w.val
  obtain ⟨n, ⟨h⟩⟩ := (Algebra.isSplittingField_iff F D w.Completion).1
    (Algebra.IsSplittingField.of_isScalarTower F D v.Completion (hs v) _)
  exact (Algebra.isSplittingField_iff K E w.Completion).2
    ⟨n, ⟨(Algebra.TensorProduct.baseChangeTowerAlgEquiv F K D w.Completion).trans h⟩⟩

end TauCeti.NumberField
