/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Index
public import TauCeti.NumberTheory.WeilNumber.TateInvariant
import TauCeti.Algebra.AddCircle
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
import TauCeti.NumberTheory.NumberField.PrimeIdeal

/-!
# The Brauer class and the division algebra of a Weil number

Let `π` be an algebraic integer of a number field `K` that is a Weil `p ^ a`-number of weight `1`.
There is exactly one Brauer class of `K` whose invariant is Tate's invariant `f(v) ord_v(π) / a` at
each finite place `v`, `1 / 2` at each real place, and `0` at each complex place. Such a class
exists because these numbers add up to an integer (the sum formula). It is unique because a Brauer
class of a number field is determined by its local invariants (the Hasse principle).

For `K = ℚ(π)`, this class is the one of the endomorphism algebra of a simple abelian variety with
Frobenius `π` over the field with `p ^ a` elements. The order `e` of the class determines the
dimension `e [K : ℚ] / 2` of the variety. Abelian varieties do not occur in this file.

If `K` has a real place, then `π ^ 2 = p ^ a`, and the class has order `2`. For example,
for `p = 2`, `a = 2` and `π = 2` in `ℚ`, it is the class of the quaternion algebra ramified at `2`
and infinity.

## Main definitions

* `TauCeti.IsWeilNumber.brauerClass`: the Brauer class with Tate's invariants.

## Main results

* `TauCeti.IsWeilNumber.finiteInvAt_brauerClass` and `infiniteInvAt_brauerClass_of_isReal`: the
  local invariants.
* `TauCeti.IsWeilNumber.eq_brauerClass`: a class with these invariants is the class of `π`.
* `TauCeti.IsWeilNumber.exists_divisionAlgebra`: a central division algebra with this class. Its
  dimension is the square of the order of the class. It is unique up to isomorphism.
* `TauCeti.IsWeilNumber.addOrderOf_brauerClass_of_isReal`: the class has order `2` if `K` has a real
  place.

## References

* J. Tate, *Classes d'isogénie des variétés abéliennes sur un corps fini (d'après T. Honda)*,
  Séminaire Bourbaki, exposé 352 (1968/69), Théorème 1.
* W. C. Waterhouse, *Abelian varieties over finite fields* (1969), Chapter 2.
-/

public section

open TauCeti.ClassFieldTheory Ideal IsDedekindDomain NumberField

namespace TauCeti.IsWeilNumber

variable {K : Type} [Field K] [NumberField K] {p a : ℕ} {π : 𝓞 K}

/-- The local invariants that Tate's theorem prescribes for a Weil number come from a class. -/
private theorem exists_br (hπ : IsWeilNumber ((p : ℝ) ^ a) 1 (π : K)) (hp : p.Prime) :
    ∃ x : Br K, (∀ v : HeightOneSpectrum (𝓞 K),
        finiteInvAt K v x = (tateInvariant a π v.asIdeal : ℚ)) ∧
      ∀ w : InfinitePlace K, w.IsReal → infiniteInvAt K w x = (1 / 2 : ℚ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  have hinj : Function.Injective (HeightOneSpectrum.asIdeal (R := 𝓞 K)) :=
    fun _ _ ↦ HeightOneSpectrum.ext
  let S := (primesOverFinset (span {(p : ℤ)}) (𝓞 K)).preimage HeightOneSpectrum.asIdeal hinj.injOn
  let g (w : InfinitePlace K) : AddCircle (1 : ℚ) := if w.IsReal then (1 / 2 : ℚ) else 0
  have hS (v) (hv : v ∉ S) : ((tateInvariant a π v.asIdeal : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    rw [IsWeilNumber.tateInvariant_eq_zero (n := 1) (p := p) (by exact_mod_cast hπ) fun hpv ↦ hv ?_,
      AddCircle.coe_zero]
    exact Finset.mem_preimage.2 ((mem_primesOverFinset_iff hp0 _).2
      ⟨v.isPrime, (NumberField.liesOver_span_natCast_iff v.isPrime.ne_top).2 hpv⟩)
  have hsumS : ∑ v ∈ S, tateInvariant a π v.asIdeal =
      ∑ v ∈ primesOverFinset (span {(p : ℤ)}) (𝓞 K), tateInvariant a π v := by
    refine Finset.sum_preimage _ _ _ _ fun v _ hv ↦ tateInvariant_eq_zero_of_not_prime ?_ a π
    exact fun h ↦ hv ⟨⟨v, isPrime_of_prime h, h.ne_zero⟩, rfl⟩
  have hsum : ∑ v ∈ S, ((tateInvariant a π v.asIdeal : ℚ) : AddCircle (1 : ℚ)) + ∑ w, g w = 0 := by
    have hg : ∑ w, g w = ((InfinitePlace.nrRealPlaces K / 2 : ℚ) : AddCircle (1 : ℚ)) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, ← AddCircle.coe_nsmul,
        InfinitePlace.nrRealPlaces, Fintype.card_subtype, nsmul_eq_mul, mul_one_div]
    rw [hg, ← QuotientAddGroup.mk_sum, hsumS, ← AddCircle.coe_add,
      hπ.sum_tateInvariant_add_nrRealPlaces_div_two hp, AddCircle.coe_eq_zero_iff]
    exact ⟨InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K, by simp⟩
  have hg (w : InfinitePlace K) (hw : w.IsReal) : g w = (1 / 2 : ℚ) := ite_eq_left hw
  have hgr (w : InfinitePlace K) (hw : w.IsReal) :
      g w ∈ AddSubgroup.torsionBy (AddCircle (1 : ℚ)) 2 := by
    rw [hg w hw]
    exact mod_cast AddCircle.coe_period_div_mem_torsionBy (1 : ℚ) (n := 2)
  have hgc (w : InfinitePlace K) (hw : w.IsComplex) : g w = 0 :=
    ite_eq_right (InfinitePlace.not_isReal_iff_isComplex.2 hw)
  obtain ⟨x, hfin, hinf⟩ := exists_br_of_sum_eq_zero K S _ hS g hgr hgc hsum
  exact ⟨x, hfin, fun w hw ↦ (hinf w).trans (hg w hw)⟩

/-- **The Brauer class of a Weil number.** For an algebraic integer `π` of `K` that is a Weil
`p ^ a`-number of weight `1`, this is the class whose invariant is Tate's invariant
`f(v) ord_v(π) / a` at each finite place `v`, `1 / 2` at each real place, and `0` at each complex
place. -/
noncomputable def brauerClass (hπ : IsWeilNumber ((p : ℝ) ^ a) 1 (π : K)) (hp : p.Prime) : Br K :=
  (hπ.exists_br hp).choose

variable (hπ : IsWeilNumber ((p : ℝ) ^ a) 1 (π : K)) (hp : p.Prime)

/-- The invariant at a finite place is Tate's invariant. -/
@[simp]
theorem finiteInvAt_brauerClass (v : HeightOneSpectrum (𝓞 K)) :
    finiteInvAt K v (hπ.brauerClass hp) = (tateInvariant a π v.asIdeal : ℚ) :=
  (hπ.exists_br hp).choose_spec.1 v

/-- The invariant at a real place is `1 / 2`. -/
@[simp]
theorem infiniteInvAt_brauerClass_of_isReal {w : InfinitePlace K} (hw : w.IsReal) :
    infiniteInvAt K w (hπ.brauerClass hp) = (1 / 2 : ℚ) :=
  (hπ.exists_br hp).choose_spec.2 w hw

/-- The class of `π` is determined by its invariants at the finite and the real places. -/
theorem eq_brauerClass {x : Br K}
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K),
      finiteInvAt K v x = (tateInvariant a π v.asIdeal : ℚ))
    (hreal : ∀ w : InfinitePlace K, w.IsReal → infiniteInvAt K w x = (1 / 2 : ℚ)) :
    x = hπ.brauerClass hp := by
  refine br_ext_of_invAt (fun v ↦ ?_) fun w hw ↦ ?_
  · rw [hfin, finiteInvAt_brauerClass]
  · rw [hreal w hw, hπ.infiniteInvAt_brauerClass_of_isReal hp hw]

/-- **The division algebra of a Weil number.** There is a central division algebra over `K` with the
class of `π`. Its dimension is the square of the order of the class. Each central division algebra
over `K` with the class of `π` is isomorphic to it. -/
theorem exists_divisionAlgebra :
    ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra K D) (_ : Algebra.IsCentral K D)
      (_ : FiniteDimensional K D),
      brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K D))) = hπ.brauerClass hp ∧
      Module.finrank K D = addOrderOf (hπ.brauerClass hp) ^ 2 ∧
      ∀ (E : Type) [DivisionRing E] [Algebra K E] [Algebra.IsCentral K E] [FiniteDimensional K E],
        brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K E))) = hπ.brauerClass hp →
          Nonempty (E ≃ₐ[K] D) :=
  exists_divisionAlgebra_of_br _

/-- **Real Weil numbers.** If `K` has a real place, the class of `π` has order `2`. -/
theorem addOrderOf_brauerClass_of_isReal {w : InfinitePlace K} (hw : w.IsReal) :
    addOrderOf (hπ.brauerClass hp) = 2 := by
  have hsq : π ^ 2 = (p : 𝓞 K) ^ a := by
    have h : IsWeilNumber ((p ^ a : ℕ) : ℝ) (1 : ℕ) (π : K) := by exact_mod_cast hπ
    exact RingOfIntegers.ext (by simpa using h.sq_eq_of_ringHom_real (w.embedding_of_isReal hw))
  refine addOrderOf_eq_prime ?_ fun h ↦ ?_
  · refine (nsmul_eq_zero_iff_forall_finiteInvAt_infiniteInvAt K 2 _).2 ⟨fun v ↦ ?_, fun w ↦
      AddSubgroup.torsionBy.nsmul_iff.1 (infiniteInvAt_mem_torsionBy_two K w _)⟩
    -- Twice Tate's invariant of `π` is that of `p ^ a`: it is `f(v) ord_v(p)`, or `0` for `a = 0`.
    rw [finiteInvAt_brauerClass, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← tateInvariant_pow, hsq]
    rcases eq_or_ne a 0 with rfl | ha
    · rw [tateInvariant_zero_left, AddCircle.coe_zero]
    · classical
      have h := tateInvariant_mul_pow ha 1 (p : 𝓞 K) v.asIdeal
      rw [one_mul] at h
      rw [h, tateInvariant_def, Nat.cast_one, div_one, AddCircle.coe_eq_zero_iff]
      exact ⟨v.asIdeal.inertiaDeg ℤ * (UniqueFactorizationMonoid.normalizedFactors
        (span {(p : 𝓞 K)})).count v.asIdeal, by simp⟩
  · refine AddCircle.coe_one_div_two_ne_zero ?_
    rw [← hπ.infiniteInvAt_brauerClass_of_isReal hp hw, h, map_zero]

end TauCeti.IsWeilNumber
