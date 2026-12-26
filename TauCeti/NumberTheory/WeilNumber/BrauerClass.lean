/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Index
public import TauCeti.NumberTheory.WeilNumber.TateInvariant
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Exactness
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.Period

/-!
# The Brauer class and the division algebra of a Weil number

Let `π` be an algebraic integer of a number field `K` that is a Weil `p ^ a`-number of weight `1`.
There is exactly one Brauer class of `K` whose invariant is Tate's invariant `f(v) ord_v(π) / a` at
each finite place `v`, `1 / 2` at each real place, and `0` at each complex place. The reason is the
sum formula: these numbers add up to an integer.

For `K = ℚ(π)`, this class is the one of the endomorphism algebra of a simple abelian variety with
Frobenius `π` over the field with `p ^ a` elements. The order `e` of the class determines the
dimension `e [K : ℚ] / 2` of the variety. Abelian varieties do not occur in this file.

If `K` has a real place, then `π ^ 2 = p ^ a`, and the class has order `2`. For example,
for `p = 2`, `a = 2` and `π = 2` in `ℚ`, it is the class of the quaternion algebra ramified at `2`
and infinity.

## Main definitions

* `TauCeti.IsWeilNumber.brauerClass`: the Brauer class with Tate's invariants.

## Main results

* `TauCeti.IsWeilNumber.finiteInvAt_brauerClass`, `infiniteInvAt_brauerClass_of_isReal` and
  `infiniteInvAt_brauerClass_of_isComplex`: the local invariants.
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
      (∀ w : InfinitePlace K, w.IsReal → infiniteInvAt K w x = (1 / 2 : ℚ)) ∧
      ∀ w : InfinitePlace K, w.IsComplex → infiniteInvAt K w x = 0 := by
  classical
  have hp0 : span {(p : ℤ)} ≠ ⊥ := by simpa using hp.ne_zero
  have hmax : (span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible
  have hinj : Function.Injective (HeightOneSpectrum.asIdeal (R := 𝓞 K)) :=
    fun _ _ ↦ HeightOneSpectrum.ext
  let S := (primesOverFinset (span {(p : ℤ)}) (𝓞 K)).preimage HeightOneSpectrum.asIdeal hinj.injOn
  let g (w : InfinitePlace K) : AddCircle (1 : ℚ) := if w.IsReal then (1 / 2 : ℚ) else 0
  have hS (v) (hv : v ∉ S) : ((tateInvariant a π v.asIdeal : ℚ) : AddCircle (1 : ℚ)) = 0 := by
    rw [IsWeilNumber.tateInvariant_eq_zero (n := 1) (p := p) (by exact_mod_cast hπ) fun hpv ↦ hv ?_,
      AddCircle.coe_zero]
    refine Finset.mem_preimage.2 ((mem_primesOverFinset_iff hp0 _).2 ⟨v.isPrime, ⟨?_⟩⟩)
    refine hmax.eq_of_le (IsPrime.under ℤ v.asIdeal).ne_top ?_
    simpa [span_le, mem_comap] using hpv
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
    refine AddSubgroup.torsionBy.nsmul_iff.2 ?_
    rw [hg w hw, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  have hgc (w : InfinitePlace K) (hw : w.IsComplex) : g w = 0 :=
    ite_eq_right (InfinitePlace.not_isReal_iff_isComplex.2 hw)
  obtain ⟨x, hfin, hinf⟩ := exists_br_of_sum_eq_zero K S _ hS g hgr hgc hsum
  exact ⟨x, hfin, fun w hw ↦ (hinf w).trans (hg w hw), fun w hw ↦ (hinf w).trans (hgc w hw)⟩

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
theorem infiniteInvAt_brauerClass_of_isReal {w : InfinitePlace K} (hw : w.IsReal) :
    infiniteInvAt K w (hπ.brauerClass hp) = (1 / 2 : ℚ) :=
  (hπ.exists_br hp).choose_spec.2.1 w hw

/-- The invariant at a complex place is `0`. -/
theorem infiniteInvAt_brauerClass_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex) :
    infiniteInvAt K w (hπ.brauerClass hp) = 0 :=
  (hπ.exists_br hp).choose_spec.2.2 w hw

/-- The class of `π` is determined by its invariants at the finite and the real places. -/
theorem eq_brauerClass {x : Br K}
    (hfin : ∀ v : HeightOneSpectrum (𝓞 K),
      finiteInvAt K v x = (tateInvariant a π v.asIdeal : ℚ))
    (hreal : ∀ w : InfinitePlace K, w.IsReal → infiniteInvAt K w x = (1 / 2 : ℚ)) :
    x = hπ.brauerClass hp := by
  rw [← sub_eq_zero, ← one_nsmul (x - _), nsmul_eq_zero_iff_forall_finiteInvAt_infiniteInvAt]
  refine ⟨fun v ↦ by simp [hfin], fun w ↦ ?_⟩
  rcases w.isReal_or_isComplex with hw | hw
  · rw [one_nsmul, map_sub, hreal w hw, hπ.infiniteInvAt_brauerClass_of_isReal hp hw, sub_self]
  · rw [infiniteInvAt_apply, infiniteInvMap_eq_zero_of_isComplex w hw, nsmul_zero]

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
          Nonempty (E ≃ₐ[K] D) := by
  obtain ⟨D, _, _, _, _, hD⟩ := BrauerGroup.exists_eq_mk_centralDivisionRing K
    ((brauerGroupEquivBr K).symm (hπ.brauerClass hp)).toMul
  have hx : brauerGroupEquivBr K (.ofMul (BrauerGroup.mk (CSA.of K D))) = hπ.brauerClass hp := by
    rw [← hD, ofMul_toMul, AddEquiv.apply_symm_apply]
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, hx, ?_, ?_⟩
  · rw [← hx, CSA.addOrderOf_brauerGroupEquivBr_mk_eq_index]
    exact ((congrArg (· ^ 2) (Algebra.index_eq_deg_of_divisionRing (K := K) D)).trans
      (Algebra.deg_sq K D)).symm
  · intro E _ _ _ _ hE
    exact BrauerGroup.nonempty_algEquiv_of_mk_eq_mk
      (Additive.ofMul.injective ((brauerGroupEquivBr K).injective (hE.trans hx.symm)))

/-- **Real Weil numbers.** If `K` has a real place, the class of `π` has order `2`. -/
theorem addOrderOf_brauerClass_of_isReal {w : InfinitePlace K} (hw : w.IsReal) :
    addOrderOf (hπ.brauerClass hp) = 2 := by
  have hsq : π ^ 2 = (p : 𝓞 K) ^ a := by
    have h := hπ.apply_sq_eq (InfinitePlace.embedding_of_isReal hw)
    refine RingOfIntegers.ext ((InfinitePlace.embedding_of_isReal hw).injective ?_)
    simpa using h
  refine addOrderOf_eq_prime ?_ fun h ↦ ?_
  · refine (nsmul_eq_zero_iff_forall_finiteInvAt_infiniteInvAt K 2 _).2 ⟨fun v ↦ ?_, fun w ↦ ?_⟩
    · classical
      -- Twice Tate's invariant is `f(v) ord_v(p)`, or `0` for `a = 0`.
      rw [finiteInvAt_brauerClass, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← tateInvariant_pow, hsq,
        tateInvariant_pow, tateInvariant_def, AddCircle.coe_eq_zero_iff]
      rcases eq_or_ne a 0 with rfl | ha
      · exact ⟨0, by simp⟩
      · refine ⟨v.asIdeal.inertiaDeg ℤ * (UniqueFactorizationMonoid.normalizedFactors
          (span {(p : 𝓞 K)})).count v.asIdeal, ?_⟩
        have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
        rw [zsmul_eq_mul, mul_one]
        push_cast
        field_simp
    · rcases w.isReal_or_isComplex with hw | hw
      · rw [hπ.infiniteInvAt_brauerClass_of_isReal hp hw, ← AddCircle.coe_nsmul,
          AddCircle.coe_eq_zero_iff]
        exact ⟨1, by norm_num⟩
      · rw [hπ.infiniteInvAt_brauerClass_of_isComplex hp hw, nsmul_zero]
  · have h2 := hπ.infiniteInvAt_brauerClass_of_isReal hp hw
    rw [h, map_zero, eq_comm, AddCircle.coe_eq_zero_iff] at h2
    obtain ⟨n, hn⟩ := h2
    have hn2 : (n * 2 : ℚ) = 1 := by
      rw [zsmul_one] at hn
      rw [hn]
      norm_num
    have : n * 2 = 1 := by exact_mod_cast hn2
    omega

end TauCeti.IsWeilNumber
