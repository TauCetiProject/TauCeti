/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.Dictionary
public import TauCeti.Algebra.AddCircle
import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Data.Multiset.Fintype
import TauCeti.GroupTheory.GroupAction.Free

/-!
# The rotation number of a hypergeometric parameter pair

This file develops the generic theory of the rotation number of a parameter pair.  It is the
order of the group of translations of `ℚ/ℤ` stabilizing both parameter multisets.  For positive
degree this group is finite, its order divides the common denominator, and (in the cyclotomic
case, see `rotationNumber_eq_gcd` in the next milestone) it is the gcd of the signed gamma
entries.

The stabilizer is Mathlib's `AddAction.stabilizer (AddCircle (1 : ℚ)) P`. This file proves the
definitions and the generic finite, denominator and degree part:
* `TauCeti.Hypergeometric.Parameters.rotationNumber`
* `stabilizer_finite`, `rotationNumber_pos`, `rotationNumber_dvd_denominator`,
  `rotationNumber_dvd_degree`
* `CyclotomicData.rotationNumber`

The cyclotomic identification with `gammaMultiset.gcd` is the remaining headline.
-/

public section

namespace TauCeti.Hypergeometric

namespace Parameters

/-- **1.8, the rotation number**: the order of the translation stabilizer. -/
noncomputable def rotationNumber (P : Parameters) : ℕ :=
  Nat.card (AddAction.stabilizer (AddCircle (1 : ℚ)) P)

theorem rotationNumber_def (P : Parameters) :
    P.rotationNumber = Nat.card (AddAction.stabilizer (AddCircle (1 : ℚ)) P) := (rfl)

theorem rotationNumber_eq_natCard (P : Parameters) :
    P.rotationNumber = Nat.card {ρ : AddCircle (1 : ℚ) // ρ +ᵥ P = P} := (rfl)

/-- A translation stabilizing `P` permutes the multiset `α`. -/
private theorem map_vadd_α {P : Parameters} {ρ : AddCircle (1 : ℚ)} (hρ : ρ +ᵥ P = P) :
    P.α.map (ρ + ·) = P.α := by
  simpa [vadd_α] using congrArg (fun Q : Parameters => Q.α) hρ

/-- For positive degree the stabilizer is finite: it injects into `α` by translation by a fixed
element of `α`. -/
theorem stabilizer_finite (P : Parameters) (hd : 0 < P.degree) :
    Finite (AddAction.stabilizer (AddCircle (1 : ℚ)) P) := by
  classical
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by
    rw [P.card_α]
    exact hd)
  let g : AddAction.stabilizer (AddCircle (1 : ℚ)) P →
      {x : AddCircle (1 : ℚ) // x ∈ P.α.toFinset} := fun ρ =>
    ⟨(ρ : AddCircle (1 : ℚ)) + a, by
      have hv : (ρ : AddCircle (1 : ℚ)) +ᵥ P = P :=
        AddAction.mem_stabilizer_iff.mp ρ.property
      have hmem : (ρ : AddCircle (1 : ℚ)) + a ∈ P.α := by
        rw [← map_vadd_α hv]
        exact Multiset.mem_map_of_mem _ ha
      simpa using hmem⟩
  have hg : Function.Injective g := by
    intro x y hxy
    have hval := congrArg Subtype.val hxy
    apply Subtype.ext
    exact add_right_cancel hval
  exact Finite.of_injective g hg

theorem rotationNumber_pos (P : Parameters) (hd : 0 < P.degree) : 0 < P.rotationNumber := by
  have hnon : Nonempty (AddAction.stabilizer (AddCircle (1 : ℚ)) P) :=
    ⟨0, AddSubgroup.zero_mem _⟩
  rw [rotationNumber_def]
  exact @Nat.card_pos _ hnon (P.stabilizer_finite hd)

/-- The empty parameter pair has infinite stabilizer and rotation number `0`. -/
theorem rotationNumber_of_degree_eq_zero (P : Parameters) (hd : P.degree = 0) :
    P.rotationNumber = 0 := by
  obtain ⟨hα, hβ⟩ := P.degree_eq_zero_iff.1 hd
  have htop : AddAction.stabilizer (AddCircle (1 : ℚ)) P = ⊤ := by
    ext ρ
    rw [AddAction.mem_stabilizer_iff]
    simp only [AddSubgroup.mem_top]
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    ext <;> simp [hα, hβ]
  rw [rotationNumber_def, htop, AddSubgroup.card_top]
  exact Nat.card_eq_zero_of_infinite

/-- The rotation number divides the common denominator. -/
theorem rotationNumber_dvd_denominator (P : Parameters) (hd : 0 < P.degree) :
    P.rotationNumber ∣ P.denominator := by
  classical
  have hH : AddAction.stabilizer (AddCircle (1 : ℚ)) P =
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (P.rotationNumber : ℤ) :=
    AddCircle.eq_torsionBy_of_natCard_eq (1 : ℚ)
      (Nat.cast_ne_zero.2 (P.rotationNumber_pos hd).ne') rfl
  have hle : AddAction.stabilizer (AddCircle (1 : ℚ)) P ≤
      AddSubgroup.torsionBy (AddCircle (1 : ℚ)) (P.denominator : ℤ) := by
    intro ρ hρ
    rw [AddSubgroup.torsionBy.nsmul_iff]
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by
      rw [P.card_α]
      exact hd)
    have hv : (ρ : AddCircle (1 : ℚ)) +ᵥ P = P := AddAction.mem_stabilizer_iff.mp hρ
    have hmem : (ρ : AddCircle (1 : ℚ)) + a ∈ P.α := by
      rw [← map_vadd_α hv]
      exact Multiset.mem_map_of_mem _ ha
    have hsum : (P.denominator : ℤ) • ((ρ : AddCircle (1 : ℚ)) + a) = 0 := by
      simpa using P.denominator_nsmul_eq_zero (Multiset.mem_add.mpr (Or.inl hmem))
    have ha0 : (P.denominator : ℤ) • a = 0 := by
      simpa using P.denominator_nsmul_eq_zero (Multiset.mem_add.mpr (Or.inl ha))
    rw [smul_add] at hsum
    rw [ha0, add_zero] at hsum
    exact hsum
  rw [hH] at hle
  exact (AddCircle.torsionBy_le_torsionBy_iff (p := (1 : ℚ))).mp hle

/-- The stabilizer acts on the occurrences of `α` in its enumeration finset, translating the
class and keeping the occurrence index. -/
private instance stabilizerVAdd (P : Parameters) :
    VAdd (AddAction.stabilizer (AddCircle (1 : ℚ)) P) ↥P.α.toEnumFinset where
  vadd ρ p :=
    ⟨((ρ : AddCircle (1 : ℚ)) + p.val.1, p.val.2), by
      have hv : (ρ : AddCircle (1 : ℚ)) +ᵥ P = P :=
        AddAction.mem_stabilizer_iff.mp ρ.property
      have hcount : P.α.count ((ρ : AddCircle (1 : ℚ)) + p.val.1) = P.α.count p.val.1 := by
        have h := Multiset.count_map_eq_count' (fun x : AddCircle (1 : ℚ) =>
          (ρ : AddCircle (1 : ℚ)) + x) P.α (fun _ _ h ↦ add_left_cancel h) p.val.1
        simpa [map_vadd_α hv] using h
      have hp : p.val.2 < P.α.count p.val.1 :=
        (Multiset.mem_toEnumFinset P.α p.val).mp p.property
      rw [Multiset.mem_toEnumFinset, hcount]
      exact hp⟩

private instance stabilizerAddAction (P : Parameters) :
    AddAction (AddAction.stabilizer (AddCircle (1 : ℚ)) P) ↥P.α.toEnumFinset where
  zero_vadd p := by
    apply Subtype.ext
    change ((0 : AddCircle (1 : ℚ)) + p.val.1, p.val.2) = p.val
    simp
  add_vadd ρ σ p := by
    apply Subtype.ext
    change ((((ρ + σ : AddAction.stabilizer (AddCircle (1 : ℚ)) P) :
      AddCircle (1 : ℚ)) + p.val.1, p.val.2) : AddCircle (1 : ℚ) × ℕ) =
      ((ρ : AddCircle (1 : ℚ)) + ((σ : AddCircle (1 : ℚ)) + p.val.1), p.val.2)
    simp [add_assoc]

/-- The stabilizer action on the occurrences of `α` is free. -/
private instance stabilizerIsCancelSMul (P : Parameters) :
    IsCancelSMul (Multiplicative (AddAction.stabilizer (AddCircle (1 : ℚ)) P))
      ↥P.α.toEnumFinset :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x hgx => by
    have hx : (g.toAdd : AddAction.stabilizer (AddCircle (1 : ℚ)) P) +ᵥ x = x := by
      simpa using hgx
    have hval : ((g.toAdd : AddAction.stabilizer (AddCircle (1 : ℚ)) P) :
        AddCircle (1 : ℚ)) + x.val.1 = x.val.1 :=
      congrArg (fun p : ↥P.α.toEnumFinset => p.val.1) hx
    have h0val : ((g.toAdd : AddAction.stabilizer (AddCircle (1 : ℚ)) P) :
        AddCircle (1 : ℚ)) = 0 := by
      have h' : ((g.toAdd : AddAction.stabilizer (AddCircle (1 : ℚ)) P) :
          AddCircle (1 : ℚ)) + x.val.1 =
          (0 : AddCircle (1 : ℚ)) + x.val.1 := by simpa using hval
      exact add_right_cancel h'
    have h0 : (g.toAdd : AddAction.stabilizer (AddCircle (1 : ℚ)) P) = 0 :=
      Subtype.ext h0val
    exact Multiplicative.toAdd.injective (by simpa using h0)

/-- **The rotation number divides the degree.** -/
theorem rotationNumber_dvd_degree (P : Parameters) (_hd : 0 < P.degree) :
    P.rotationNumber ∣ P.degree := by
  classical
  have hdvd : Nat.card (Multiplicative (AddAction.stabilizer (AddCircle (1 : ℚ)) P)) ∣
      Nat.card ↥P.α.toEnumFinset :=
    MulAction.natCard_dvd_natCard_of_isCancelSMul
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_finsetCard,
    Multiset.card_toEnumFinset, P.card_α] at hdvd
  simpa [rotationNumber_def] using hdvd

end Parameters

namespace CyclotomicData

variable (D : CyclotomicData)

/-- **1.8, the rotation number of a cyclotomic datum.** -/
noncomputable def rotationNumber : ℕ := D.toParameters.rotationNumber

theorem rotationNumber_def : D.rotationNumber = D.toParameters.rotationNumber := (rfl)

theorem rotationNumber_dvd_denominator (hd : 0 < D.degree) :
    D.rotationNumber ∣ D.toParameters.denominator :=
  D.toParameters.rotationNumber_dvd_denominator (by simpa [degree_toParameters] using hd)

theorem rotationNumber_dvd_degree (hd : 0 < D.degree) :
    D.rotationNumber ∣ D.degree := by
  simpa [rotationNumber_def, degree_toParameters] using
    D.toParameters.rotationNumber_dvd_degree (by simpa [degree_toParameters] using hd)

theorem rotationNumber_of_degree_eq_zero (hd : D.degree = 0) : D.rotationNumber = 0 := by
  rw [rotationNumber_def]
  exact D.toParameters.rotationNumber_of_degree_eq_zero
    (by simpa [degree_toParameters] using hd)

end CyclotomicData

end TauCeti.Hypergeometric
