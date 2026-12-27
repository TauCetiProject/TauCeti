/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.EllipticCurve
public import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Local invariant sets of elliptic families

For a family of minimal integral short equations, `invLocal F p` is the closure of its
invariant pairs in the p-adic plane with the singular locus removed. The closure retains
local minimality because the allowed coefficient pairs form a compact set.

`mem_image_invariants_iff_local` recovers the global invariant set from these local sets
and the real condition when the family is defined by relatively closed local conditions.
This allows the same local tests to be used in the count of integral two-coverings.
The normalization `(I, J) = (-3A, -27B)` matters at three.

## Reference

M. Bhargava and A. Shankar, *Binary quartic forms having bounded invariants, and the
boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §3,
(48) and the local conditions in §§3.2–3.3.
-/

public section

namespace TauCeti.EllipticFamily

open WeierstrassCurve

variable {F : Set Carrier} {p : ℕ} [Fact p.Prime]

/-- The nonsingular part of the p-adic closure of the invariant pairs of `F`. -/
noncomputable def invLocal (F : Set Carrier) (p : ℕ) [Fact p.Prime] : Set (ℤ_[p] × ℤ_[p]) :=
  closure ((fun E : Carrier ↦ ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p]))) '' F) ∩
    {q | 4 * q.1 ^ 3 - q.2 ^ 2 ≠ 0}

theorem mem_invLocal {q : ℤ_[p] × ℤ_[p]} :
    q ∈ invLocal F p ↔
      q ∈ closure ((fun E : Carrier ↦ ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p]))) '' F) ∧
        4 * q.1 ^ 3 - q.2 ^ 2 ≠ 0 := Iff.rfl

theorem invLocal_mono {G : Set Carrier} (h : F ⊆ G) : invLocal F p ⊆ invLocal G p :=
  Set.inter_subset_inter_left _ (closure_mono (Set.image_mono h))

/-- The invariant pair of each member survives removal of the singular locus. -/
theorem invariants_mem_invLocal {E : Carrier} (h : E ∈ F) :
    ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p])) ∈ invLocal F p := by
  refine mem_invLocal.mpr ⟨subset_closure ⟨E, h, rfl⟩, ?_⟩
  have hne : 4 * E.invI ^ 3 - E.invJ ^ 2 ≠ 0 := by
    rw [E.four_mul_invI_pow_three_sub_invJ_sq]
    exact mul_ne_zero (by decide) E.four_mul_a₄_pow_three_add_ne_zero
  dsimp only
  exact_mod_cast hne

/-- Even a limit of invariant pairs admits p-adic coefficients with no simultaneous
fourth and sixth power divisibility. -/
theorem exists_minimalPair_of_mem_closure {q : ℤ_[p] × ℤ_[p]}
    (hq : q ∈ closure ((fun E : Carrier ↦ ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p]))) '' F)) :
    ∃ A B : ℤ_[p], q.1 = -3 * A ∧ q.2 = -27 * B ∧
      ¬ ((p : ℤ_[p]) ^ 4 ∣ A ∧ (p : ℤ_[p]) ^ 6 ∣ B) := by
  let M : Set (ℤ_[p] × ℤ_[p]) :=
    {z | ¬ ((p : ℤ_[p]) ^ 4 ∣ z.1 ∧ (p : ℤ_[p]) ^ 6 ∣ z.2)}
  have hM : IsCompact M := by
    have ho := (PadicInt.isOpen_span_pow (p := p) 4).prod
      (PadicInt.isOpen_span_pow (p := p) 6)
    convert ho.isClosed_compl.isCompact using 1
    ext z
    simp only [M, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_prod, SetLike.mem_coe,
      Ideal.mem_span_singleton]
  let L : ℤ_[p] × ℤ_[p] → ℤ_[p] × ℤ_[p] := fun z ↦ (-3 * z.1, -27 * z.2)
  have hc : IsClosed (L '' M) := (hM.image (by unfold L; fun_prop)).isClosed
  have hs : (fun E : Carrier ↦ ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p]))) '' F ⊆ L '' M := by
    rintro _ ⟨E, _, rfl⟩
    refine ⟨(E.model.a₄, E.model.a₆), ?_, by simp [L, E.invI_def, E.invJ_def]⟩
    simpa only [M, Set.mem_ofPred_eq, PadicInt.pow_p_dvd_int_iff] using
      E.isMinimalPairNF.not_dvd_and_dvd (Fact.out : p.Prime)
  obtain ⟨⟨A, B⟩, hm, rfl⟩ := closure_minimal hs hc hq
  exact ⟨A, B, rfl, rfl, hm⟩

/-- The condition at three restores precisely the divisibilities needed to write the
integral pair as `(-3A, -27B)`. -/
theorem exists_coefficients_of_mem_invLocal_three {I J : ℤ}
    (h : ((I : ℤ_[3]), (J : ℤ_[3])) ∈ invLocal F 3) :
    ∃ A B : ℤ, I = -3 * A ∧ J = -27 * B := by
  obtain ⟨A, B, hi, hj, _⟩ := exists_minimalPair_of_mem_closure (mem_invLocal.mp h).1
  have hI : (-3 : ℤ) ∣ I := by
    rw [neg_dvd]
    simpa using (PadicInt.pow_p_dvd_int_iff (p := 3) 1 I).mp ⟨-A, by
      simpa [neg_mul] using hi⟩
  have hJ : (-27 : ℤ) ∣ J := by
    rw [neg_dvd]
    have hpow := (PadicInt.pow_p_dvd_int_iff (p := 3) 3 J).mp ⟨-B, by
      norm_num [neg_mul] at hj ⊢
      exact hj⟩
    norm_num at hpow
    exact hpow
  obtain ⟨a, ha⟩ := hI
  obtain ⟨b, hb⟩ := hJ
  exact ⟨a, b, ha, hb⟩

/-- An integral short pair whose invariants pass the local test is minimal at `p`. -/
theorem not_dvd_and_dvd_of_mem_invLocal {A B : ℤ}
    (h : ((-3 * (A : ℤ_[p])), -27 * (B : ℤ_[p])) ∈ invLocal F p) :
    ¬ ((p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B) := by
  obtain ⟨a, b, hi, hj, hm⟩ := exists_minimalPair_of_mem_closure (mem_invLocal.mp h).1
  have ha : (A : ℤ_[p]) = a := mul_left_cancel₀ (by norm_num : (-3 : ℤ_[p]) ≠ 0) hi
  have hb : (B : ℤ_[p]) = b := mul_left_cancel₀ (by norm_num : (-27 : ℤ_[p]) ≠ 0) hj
  simpa only [← ha, ← hb, PadicInt.pow_p_dvd_int_iff] using hm

/-- **Integral reconstruction.** The finite-place tests alone recover a unique model
in the ambient carrier (uniqueness by `Carrier.invariants_injective`). -/
theorem exists_carrier_of_forall_mem_invLocal {I J : ℤ}
    (h : ∀ (p : ℕ) [Fact p.Prime], ((I : ℤ_[p]), (J : ℤ_[p])) ∈ invLocal F p) :
    ∃ E : Carrier, E.invariants = (I, J) := by
  obtain ⟨A, B, rfl, rfl⟩ := exists_coefficients_of_mem_invLocal_three (h 3)
  have hmin : (shortCurve A B).IsMinimalPairNF := by
    apply IsMinimalPairNF.of_forall_not_dvd
    intro p hp
    let : Fact p.Prime := ⟨hp⟩
    simpa using not_dvd_and_dvd_of_mem_invLocal (p := p) (F := F) (A := A) (B := B)
      (by simpa using h p)
  have hne : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro hz
    apply (mem_invLocal.mp (h 3)).2
    have he : 4 * (-3 * A) ^ 3 - (-27 * B) ^ 2 = 0 := by linear_combination -27 * hz
    dsimp only
    exact_mod_cast he
  refine ⟨Carrier.ofNeZero (shortCurve A B) hmin (by simpa using hne), ?_⟩
  simp [Carrier.invariants_def, Carrier.invI_def, Carrier.invJ_def]

/-- A local constraint closed in the nonsingular locus contains the corresponding
local invariant set as soon as every member satisfies the constraint. -/
theorem invLocal_subset {T : Set (ℤ_[p] × ℤ_[p])}
    (hc : ∀ q ∈ closure T, 4 * q.1 ^ 3 - q.2 ^ 2 ≠ 0 → q ∈ T)
    (h : ∀ E ∈ F, ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p])) ∈ T) :
    invLocal F p ⊆ T := by
  intro q hq
  obtain ⟨hl, hn⟩ := mem_invLocal.mp hq
  exact hc q (closure_mono (Set.image_subset_iff.mpr h) hl) hn

/-- **Local characterization of the global invariant set.** For a family specified by
a real condition and relatively closed conditions at the primes, one can replace each
finite-place constraint by the actual local invariant set. No density or independence
assumption on the conditions is needed. -/
theorem mem_image_invariants_iff_local
    {U : Set (ℝ × ℝ)} {V : (p : ℕ) → [Fact p.Prime] → Set (ℤ_[p] × ℤ_[p])}
    (hF : ∀ E : Carrier, E ∈ F ↔ ((E.invI : ℝ), (E.invJ : ℝ)) ∈ U ∧
      ∀ (p : ℕ) [Fact p.Prime], ((E.invI : ℤ_[p]), (E.invJ : ℤ_[p])) ∈ V p)
    (hc : ∀ (p : ℕ) [Fact p.Prime], ∀ q ∈ closure (V p), 4 * q.1 ^ 3 - q.2 ^ 2 ≠ 0 → q ∈ V p)
    (I J : ℤ) :
    (I, J) ∈ Carrier.invariants '' F ↔ ((I : ℝ), (J : ℝ)) ∈ U ∧
      ∀ (p : ℕ) [Fact p.Prime], ((I : ℤ_[p]), (J : ℤ_[p])) ∈ invLocal F p := by
  constructor
  · rintro ⟨E, h, he⟩
    rw [Carrier.invariants_def, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨((hF E).mp h).1, fun _ _ ↦ invariants_mem_invLocal h⟩
  · rintro ⟨hu, hv⟩
    obtain ⟨E, he⟩ := exists_carrier_of_forall_mem_invLocal hv
    refine ⟨E, (hF E).mpr ?_, he⟩
    rw [Carrier.invariants_def, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hu, fun p _ ↦ invLocal_subset (hc p) (fun e h ↦ ((hF e).mp h).2 p) (hv p)⟩

end TauCeti.EllipticFamily
